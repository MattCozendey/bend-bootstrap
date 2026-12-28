# Link: sorted lists
# ==================
#
# What one finds in a list after it got or lost a thing, and that two lists with the same
# things are the same list. All of it holds for each order (num_order.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../impl.bend as Lk
import ../../../../Shared/proofs/order.bend as Ord

# x when the comparison says so, else m
def At(-A: Data, c: Cmp, x: Maybe<&2, A>, m: Maybe<&2, A>) -> Maybe<&2, A>:
  match c:
    case EQ{}:
      x
    case LT{}:
      m
    case GT{}:
      m

def at.not(-A: Data, c: Cmp, -x: Maybe<&2, A>, -m: Maybe<&2, A>, h: {c == LT{} : Cmp}) -> {At(A, c, x, m) == m : Maybe<&2, A>}:
  %Equal.sym(Cmp, c, LT{}, h) : {At(A, _, x, m) == m : Maybe<&2, A>}
  {==}

# A thing more
# ------------

# d: how z compares with x; e: with y. x comes before y
def set.lt(-A: Data, d: Cmp, -e: Cmp, +x: A, +y: A, -r: Maybe<&2, A>, h: {d == LT{} : Cmp} -> {e == LT{} : Cmp}) ->
  {Lk.Sorted.find.if(A, d, x, u => Lk.Sorted.find.if(A, e, y, v => r)) == At(A, d, Some{x}, Lk.Sorted.find.if(A, e, y, v => r)) : Maybe<&2, A>}:
  match d:
    case LT{}:
      %Equal.sym(Cmp, e, LT{}, h({==})) : {None{} == Lk.Sorted.find.if(A, _, y, v => r) : Maybe<&2, A>}
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

# x takes the place of y
def set.eq(-A: Data, d: Cmp, -e: Cmp, +x: A, +y: A, -r: Maybe<&2, A>, h: {e == d : Cmp}) ->
  {Lk.Sorted.find.if(A, d, x, u => r) == At(A, d, Some{x}, Lk.Sorted.find.if(A, e, y, v => r)) : Maybe<&2, A>}:
  match d:
    case LT{}:
      %Equal.sym(Cmp, e, LT{}, h) : {None{} == Lk.Sorted.find.if(A, _, y, v => r) : Maybe<&2, A>}
      {==}
    case EQ{}:
      {==}
    case GT{}:
      %Equal.sym(Cmp, e, GT{}, h) : {r == Lk.Sorted.find.if(A, _, y, v => r) : Maybe<&2, A>}
      {==}

# x comes after y
def set.gt(-A: Data, +d: Cmp, e: Cmp, +x: Maybe<&2, A>, +y: A, +r: Maybe<&2, A>, -s: Maybe<&2, A>, ih: {s == At(A, d, x, r) : Maybe<&2, A>}, h: {e == EQ{} : Cmp} -> {d == LT{} : Cmp}, g: {e == LT{} : Cmp} -> {d == LT{} : Cmp}) ->
  {Lk.Sorted.find.if(A, e, y, u => s) == At(A, d, x, Lk.Sorted.find.if(A, e, y, v => r)) : Maybe<&2, A>}:
  match e:
    case LT{}:
      Equal.sym(Maybe<&2, A>, At(A, d, x, None{}), None{}, at.not(A, d, x, None{}, g({==})))
    case EQ{}:
      Equal.sym(Maybe<&2, A>, At(A, d, x, Some{y}), Some{y}, at.not(A, d, x, Some{y}, h({==})))
    case GT{}:
      ih

def one(-A: Data, d: Cmp, +x: A) -> {Lk.Sorted.find.if(A, d, x, u => None{}) == At(A, d, Some{x}, None{}) : Maybe<&2, A>}:
  match d:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

# z is as y, which comes before x
def under(~A: Data, ~cmp: A -> A -> Cmp,
  ~flip: @+a: A -> @+b: A -> {cmp(b, a) == Ord.flip(cmp(a, b)) : Cmp},
  ~same: @+a: A -> @+b: A -> @+c: A -> {cmp(a, b) == EQ{} : Cmp} -> {cmp(c, a) == cmp(c, b) : Cmp},
  +x: A, +y: A, +z: A, xy: {cmp(x, y) == GT{} : Cmp}, zy: {cmp(z, y) == EQ{} : Cmp}) -> {cmp(z, x) == LT{} : Cmp}:
  Equal.trans(Cmp, cmp(z, x), Ord.flip(cmp(x, z)), LT{}, flip(x, z), Equal.cong(Cmp, Cmp, k => Ord.flip(k), cmp(x, z), GT{}, Equal.trans(Cmp, cmp(x, z), cmp(x, y), GT{}, same(z, y, x, zy), xy)))

def set.if(~A: Data, ~cmp: A -> A -> Cmp,
  ~flip: @+a: A -> @+b: A -> {cmp(b, a) == Ord.flip(cmp(a, b)) : Cmp},
  ~trans: @+a: A -> @+b: A -> @+c: A -> {cmp(a, b) == LT{} : Cmp} -> {cmp(b, c) == LT{} : Cmp} -> {cmp(a, c) == LT{} : Cmp},
  ~same: @+a: A -> @+b: A -> @+c: A -> {cmp(a, b) == EQ{} : Cmp} -> {cmp(c, a) == cmp(c, b) : Cmp},
  c: Cmp, +x: A, +y: A, +rest: List<&2, A>, +z: A, +ec: {cmp(x, y) == c : Cmp}, ih: {Lk.Sorted.find(~A, ~cmp, Lk.Sorted.set(~A, ~cmp, rest, x), z) == At(A, cmp(z, x), Some{x}, Lk.Sorted.find(~A, ~cmp, rest, z)) : Maybe<&2, A>}) ->
  {Lk.Sorted.find(~A, ~cmp, Lk.Sorted.set.if(A, c, x, y, rest, u => Lk.Sorted.set(~A, ~cmp, rest, x)), z) == At(A, cmp(z, x), Some{x}, Lk.Sorted.find(~A, ~cmp, Con{y, rest}, z)) : Maybe<&2, A>}:
  match c:
    case LT{}:
      set.lt(A, cmp(z, x), cmp(z, y), x, y, Lk.Sorted.find(~A, ~cmp, rest, z), h => trans(z, x, y, h, ec))
    case EQ{}:
      set.eq(A, cmp(z, x), cmp(z, y), x, y, Lk.Sorted.find(~A, ~cmp, rest, z), Equal.sym(Cmp, cmp(z, x), cmp(z, y), same(x, y, z, ec)))
    case GT{}:
      +yx = Equal.trans(Cmp, cmp(y, x), Ord.flip(cmp(x, y)), LT{}, flip(x, y), Equal.cong(Cmp, Cmp, k => Ord.flip(k), cmp(x, y), GT{}, ec))
      set.gt(A, cmp(z, x), cmp(z, y), Some{x}, y, Lk.Sorted.find(~A, ~cmp, rest, z), Lk.Sorted.find(~A, ~cmp, Lk.Sorted.set(~A, ~cmp, rest, x), z), ih,
        h => under(~A, ~cmp, ~flip, ~same, x, y, z, ec, h),
        h => trans(z, y, x, h, yx))

# FACT: what one finds in xs with x is x, and else what one found before
def set.find(~A: Data, ~cmp: A -> A -> Cmp,
  ~flip: @+a: A -> @+b: A -> {cmp(b, a) == Ord.flip(cmp(a, b)) : Cmp},
  ~trans: @+a: A -> @+b: A -> @+c: A -> {cmp(a, b) == LT{} : Cmp} -> {cmp(b, c) == LT{} : Cmp} -> {cmp(a, c) == LT{} : Cmp},
  ~same: @+a: A -> @+b: A -> @+c: A -> {cmp(a, b) == EQ{} : Cmp} -> {cmp(c, a) == cmp(c, b) : Cmp},
  xs: List<&2, A>, +x: A, +z: A) -> {Lk.Sorted.find(~A, ~cmp, Lk.Sorted.set(~A, ~cmp, xs, x), z) == At(A, cmp(z, x), Some{x}, Lk.Sorted.find(~A, ~cmp, xs, z)) : Maybe<&2, A>}:
  match xs:
    case Nil{}:
      one(A, cmp(z, x), x)
    case Con{+y, +rest}:
      set.if(~A, ~cmp, ~flip, ~trans, ~same, cmp(x, y), x, y, rest, z, {==}, set.find(~A, ~cmp, ~flip, ~trans, ~same, rest, x, z))

# Lists in order
# --------------

# x comes before all of xs, if these are in order
def Low(~A: Data, ~cmp: A -> A -> Cmp, -x: A, xs: List<&2, A>) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{y, _}:
      {cmp(x, y) == LT{} : Cmp}

def Is(~A: Data, ~cmp: A -> A -> Cmp, xs: List<&2, A>) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{+x, +rest}:
      K.P2(Low(~A, ~cmp, x, rest), Is(~A, ~cmp, rest))

# one finds nothing that comes before all
def low.find(~A: Data, ~cmp: A -> A -> Cmp, xs: List<&2, A>, +x: A, h: Low(~A, ~cmp, x, xs)) -> {Lk.Sorted.find(~A, ~cmp, xs, x) == None{} : Maybe<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+y, +rest}:
      %Equal.sym(Cmp, cmp(x, y), LT{}, h) : {Lk.Sorted.find.if(A, _, y, u => Lk.Sorted.find(~A, ~cmp, rest, x)) == None{} : Maybe<&2, A>}
      {==}

# z is not after x, which comes before all of xs
def low.eq(~A: Data, ~cmp: A -> A -> Cmp,
  ~flip: @+a: A -> @+b: A -> {cmp(b, a) == Ord.flip(cmp(a, b)) : Cmp},
  ~same: @+a: A -> @+b: A -> @+c: A -> {cmp(a, b) == EQ{} : Cmp} -> {cmp(c, a) == cmp(c, b) : Cmp},
  xs: List<&2, A>, +x: A, +z: A, h: Low(~A, ~cmp, x, xs), e: {cmp(z, x) == EQ{} : Cmp}) -> Low(~A, ~cmp, z, xs):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+y, _}:
      Equal.trans(Cmp, cmp(z, y), Ord.flip(cmp(y, z)), LT{}, flip(y, z), Equal.trans(Cmp, Ord.flip(cmp(y, z)), Ord.flip(cmp(y, x)), LT{}, Equal.cong(Cmp, Cmp, k => Ord.flip(k), cmp(y, z), cmp(y, x), same(z, x, y, e)),
        Equal.trans(Cmp, Ord.flip(cmp(y, x)), cmp(x, y), LT{}, Equal.sym(Cmp, cmp(x, y), Ord.flip(cmp(y, x)), flip(y, x)), h)))

def low.trans(~A: Data, ~cmp: A -> A -> Cmp,
  ~trans: @+a: A -> @+b: A -> @+c: A -> {cmp(a, b) == LT{} : Cmp} -> {cmp(b, c) == LT{} : Cmp} -> {cmp(a, c) == LT{} : Cmp},
  xs: List<&2, A>, +x: A, +z: A, h: Low(~A, ~cmp, x, xs), e: {cmp(z, x) == LT{} : Cmp}) -> Low(~A, ~cmp, z, xs):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+y, _}:
      trans(z, x, y, e, h)

# A thing less
# ------------

# c: how x compares with y; d: z with x; e: z with y; r: what one finds after y
def cut.lt(-A: Data, d: Cmp, -e: Cmp, +y: A, +r: Maybe<&2, A>, h: {d == EQ{} : Cmp} -> {e == LT{} : Cmp}) ->
  {Lk.Sorted.find.if(A, e, y, u => r) == At(A, d, None{}, Lk.Sorted.find.if(A, e, y, u => r)) : Maybe<&2, A>}:
  match d:
    case LT{}:
      {==}
    case EQ{}:
      %Equal.sym(Cmp, e, LT{}, h({==})) : {Lk.Sorted.find.if(A, _, y, u => r) == None{} : Maybe<&2, A>}
      {==}
    case GT{}:
      {==}

def cut.eq(-A: Data, d: Cmp, -e: Cmp, +y: A, +r: Maybe<&2, A>, ed: {e == d : Cmp}, h: {d == EQ{} : Cmp} -> {r == None{} : Maybe<&2, A>}, g: {d == LT{} : Cmp} -> {r == None{} : Maybe<&2, A>}) ->
  {r == At(A, d, None{}, Lk.Sorted.find.if(A, e, y, u => r)) : Maybe<&2, A>}:
  match d:
    case LT{}:
      %Equal.sym(Cmp, e, LT{}, ed) : {r == Lk.Sorted.find.if(A, _, y, u => r) : Maybe<&2, A>}
      g({==})
    case EQ{}:
      h({==})
    case GT{}:
      %Equal.sym(Cmp, e, GT{}, ed) : {r == Lk.Sorted.find.if(A, _, y, u => r) : Maybe<&2, A>}
      {==}

def cut.if(~A: Data, ~cmp: A -> A -> Cmp,
  ~flip: @+a: A -> @+b: A -> {cmp(b, a) == Ord.flip(cmp(a, b)) : Cmp},
  ~trans: @+a: A -> @+b: A -> @+c: A -> {cmp(a, b) == LT{} : Cmp} -> {cmp(b, c) == LT{} : Cmp} -> {cmp(a, c) == LT{} : Cmp},
  ~same: @+a: A -> @+b: A -> @+c: A -> {cmp(a, b) == EQ{} : Cmp} -> {cmp(c, a) == cmp(c, b) : Cmp},
  c: Cmp, +x: A, +y: A, +rest: List<&2, A>, +z: A, +ec: {cmp(x, y) == c : Cmp}, +lo: Low(~A, ~cmp, y, rest),
  ih: {Lk.Sorted.find(~A, ~cmp, Lk.Sorted.cut(~A, ~cmp, rest, x), z) == At(A, cmp(z, x), None{}, Lk.Sorted.find(~A, ~cmp, rest, z)) : Maybe<&2, A>}) ->
  {Lk.Sorted.find(~A, ~cmp, Lk.Sorted.cut.if(A, c, y, rest, u => Lk.Sorted.cut(~A, ~cmp, rest, x)), z) == At(A, cmp(z, x), None{}, Lk.Sorted.find(~A, ~cmp, Con{y, rest}, z)) : Maybe<&2, A>}:
  match c:
    case LT{}:
      cut.lt(A, cmp(z, x), cmp(z, y), y, Lk.Sorted.find(~A, ~cmp, rest, z), h => low.eq(~A, ~cmp, ~flip, ~same, [y], x, z, ec, h))
    case EQ{}:
      +zy = Equal.sym(Cmp, cmp(z, x), cmp(z, y), same(x, y, z, ec))
      cut.eq(A, cmp(z, x), cmp(z, y), y, Lk.Sorted.find(~A, ~cmp, rest, z), zy,
        h => low.find(~A, ~cmp, rest, z, low.eq(~A, ~cmp, ~flip, ~same, rest, y, z, lo, Equal.trans(Cmp, cmp(z, y), cmp(z, x), EQ{}, zy, h))),
        h => low.find(~A, ~cmp, rest, z, low.trans(~A, ~cmp, ~trans, rest, y, z, lo, Equal.trans(Cmp, cmp(z, y), cmp(z, x), LT{}, zy, h))))
    case GT{}:
      +yx = Equal.trans(Cmp, cmp(y, x), Ord.flip(cmp(x, y)), LT{}, flip(x, y), Equal.cong(Cmp, Cmp, k => Ord.flip(k), cmp(x, y), GT{}, ec))
      set.gt(A, cmp(z, x), cmp(z, y), None{}, y, Lk.Sorted.find(~A, ~cmp, rest, z), Lk.Sorted.find(~A, ~cmp, Lk.Sorted.cut(~A, ~cmp, rest, x), z), ih,
        h => under(~A, ~cmp, ~flip, ~same, x, y, z, ec, h),
        h => trans(z, y, x, h, yx))

def none(-A: Data, d: Cmp) -> {None{} == At(A, d, None{}, None{}) : Maybe<&2, A>}:
  match d:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

# FACT: what one finds in xs without x is what one found before, but not x
def cut.find(~A: Data, ~cmp: A -> A -> Cmp,
  ~flip: @+a: A -> @+b: A -> {cmp(b, a) == Ord.flip(cmp(a, b)) : Cmp},
  ~trans: @+a: A -> @+b: A -> @+c: A -> {cmp(a, b) == LT{} : Cmp} -> {cmp(b, c) == LT{} : Cmp} -> {cmp(a, c) == LT{} : Cmp},
  ~same: @+a: A -> @+b: A -> @+c: A -> {cmp(a, b) == EQ{} : Cmp} -> {cmp(c, a) == cmp(c, b) : Cmp},
  xs: List<&2, A>, +x: A, +z: A, h: Is(~A, ~cmp, xs)) -> {Lk.Sorted.find(~A, ~cmp, Lk.Sorted.cut(~A, ~cmp, xs, x), z) == At(A, cmp(z, x), None{}, Lk.Sorted.find(~A, ~cmp, xs, z)) : Maybe<&2, A>}:
  match xs:
    case Nil{}:
      none(A, cmp(z, x))
    case Con{+y, +rest}:
      (lo, ir) = h
      cut.if(~A, ~cmp, ~flip, ~trans, ~same, cmp(x, y), x, y, rest, z, {==}, lo, cut.find(~A, ~cmp, ~flip, ~trans, ~same, rest, x, z, ir))

# The order stays
# ---------------

def low.set.if(~A: Data, ~cmp: A -> A -> Cmp, c: Cmp, +x: A, -y: A, +w: A, +more: List<&2, A>, xy: {cmp(y, x) == LT{} : Cmp}, wy: {cmp(y, w) == LT{} : Cmp}, -s: List<&2, A>) -> Low(~A, ~cmp, y, Lk.Sorted.set.if(A, c, x, w, more, u => s)):
  match c:
    case LT{}:
      xy
    case EQ{}:
      xy
    case GT{}:
      wy

# y comes before all of xs, and before x
def low.set(~A: Data, ~cmp: A -> A -> Cmp, xs: List<&2, A>, +x: A, -y: A, xy: {cmp(y, x) == LT{} : Cmp}, h: Low(~A, ~cmp, y, xs)) -> Low(~A, ~cmp, y, Lk.Sorted.set(~A, ~cmp, xs, x)):
  match xs:
    case Nil{}:
      xy
    case Con{+w, +more}:
      low.set.if(~A, ~cmp, cmp(x, w), x, y, w, more, xy, h, Lk.Sorted.set(~A, ~cmp, more, x))

def set.is.if(~A: Data, ~cmp: A -> A -> Cmp,
  ~flip: @+a: A -> @+b: A -> {cmp(b, a) == Ord.flip(cmp(a, b)) : Cmp},
  ~same: @+a: A -> @+b: A -> @+c: A -> {cmp(a, b) == EQ{} : Cmp} -> {cmp(c, a) == cmp(c, b) : Cmp},
  c: Cmp, +x: A, +y: A, +rest: List<&2, A>, +ec: {cmp(x, y) == c : Cmp}, +lo: Low(~A, ~cmp, y, rest), ir: Is(~A, ~cmp, rest), ih: Is(~A, ~cmp, Lk.Sorted.set(~A, ~cmp, rest, x))) ->
  Is(~A, ~cmp, Lk.Sorted.set.if(A, c, x, y, rest, u => Lk.Sorted.set(~A, ~cmp, rest, x))):
  match c:
    case LT{}:
      (ec, (lo, ir))
    case EQ{}:
      (low.eq(~A, ~cmp, ~flip, ~same, rest, y, x, lo, ec), ir)
    case GT{}:
      (low.set(~A, ~cmp, rest, x, y, Equal.trans(Cmp, cmp(y, x), Ord.flip(cmp(x, y)), LT{}, flip(x, y), Equal.cong(Cmp, Cmp, k => Ord.flip(k), cmp(x, y), GT{}, ec)), lo), ih)

# FACT: a list in order with x is in order
def set.is(~A: Data, ~cmp: A -> A -> Cmp,
  ~flip: @+a: A -> @+b: A -> {cmp(b, a) == Ord.flip(cmp(a, b)) : Cmp},
  ~same: @+a: A -> @+b: A -> @+c: A -> {cmp(a, b) == EQ{} : Cmp} -> {cmp(c, a) == cmp(c, b) : Cmp},
  xs: List<&2, A>, +x: A, h: Is(~A, ~cmp, xs)) -> Is(~A, ~cmp, Lk.Sorted.set(~A, ~cmp, xs, x)):
  match xs:
    case Nil{}:
      (Unit{}, Unit{})
    case Con{+y, +rest}:
      (lo, +ir) = h
      set.is.if(~A, ~cmp, ~flip, ~same, cmp(x, y), x, y, rest, {==}, lo, ir, set.is(~A, ~cmp, ~flip, ~same, rest, x, ir))

def low.cut.if(~A: Data, ~cmp: A -> A -> Cmp,
  ~trans: @+a: A -> @+b: A -> @+c: A -> {cmp(a, b) == LT{} : Cmp} -> {cmp(b, c) == LT{} : Cmp} -> {cmp(a, c) == LT{} : Cmp},
  c: Cmp, +y: A, +w: A, +more: List<&2, A>, wy: {cmp(y, w) == LT{} : Cmp}, lo: Low(~A, ~cmp, w, more), -s: List<&2, A>) -> Low(~A, ~cmp, y, Lk.Sorted.cut.if(A, c, w, more, u => s)):
  match c:
    case LT{}:
      wy
    case EQ{}:
      low.trans(~A, ~cmp, ~trans, more, w, y, lo, wy)
    case GT{}:
      wy

def low.cut(~A: Data, ~cmp: A -> A -> Cmp,
  ~trans: @+a: A -> @+b: A -> @+c: A -> {cmp(a, b) == LT{} : Cmp} -> {cmp(b, c) == LT{} : Cmp} -> {cmp(a, c) == LT{} : Cmp},
  xs: List<&2, A>, +x: A, +y: A, h: Low(~A, ~cmp, y, xs), g: Is(~A, ~cmp, xs)) -> Low(~A, ~cmp, y, Lk.Sorted.cut(~A, ~cmp, xs, x)):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+w, +more}:
      (lo, _) = g
      low.cut.if(~A, ~cmp, ~trans, cmp(x, w), y, w, more, h, lo, Lk.Sorted.cut(~A, ~cmp, more, x))

def cut.is.if(~A: Data, ~cmp: A -> A -> Cmp,
  ~trans: @+a: A -> @+b: A -> @+c: A -> {cmp(a, b) == LT{} : Cmp} -> {cmp(b, c) == LT{} : Cmp} -> {cmp(a, c) == LT{} : Cmp},
  c: Cmp, +x: A, +y: A, +rest: List<&2, A>, lo: Low(~A, ~cmp, y, rest), +ir: Is(~A, ~cmp, rest), ih: Is(~A, ~cmp, Lk.Sorted.cut(~A, ~cmp, rest, x))) ->
  Is(~A, ~cmp, Lk.Sorted.cut.if(A, c, y, rest, u => Lk.Sorted.cut(~A, ~cmp, rest, x))):
  match c:
    case LT{}:
      (lo, ir)
    case EQ{}:
      ir
    case GT{}:
      (low.cut(~A, ~cmp, ~trans, rest, x, y, lo, ir), ih)

# FACT: a list in order without x is in order
def cut.is(~A: Data, ~cmp: A -> A -> Cmp,
  ~trans: @+a: A -> @+b: A -> @+c: A -> {cmp(a, b) == LT{} : Cmp} -> {cmp(b, c) == LT{} : Cmp} -> {cmp(a, c) == LT{} : Cmp},
  xs: List<&2, A>, +x: A, h: Is(~A, ~cmp, xs)) -> Is(~A, ~cmp, Lk.Sorted.cut(~A, ~cmp, xs, x)):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+y, +rest}:
      (lo, +ir) = h
      cut.is.if(~A, ~cmp, ~trans, cmp(x, y), x, y, rest, lo, ir, cut.is(~A, ~cmp, ~trans, rest, x, ir))

# The same things
# ---------------

# p holds of each of xs
def All(-A: Data, xs: List<&2, A>, -p: A -> Data) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{x, rest}:
      K.P2(p(x), All(A, rest, p))

def all.head(-A: Data, -x: A, -rest: List<&2, A>, -p: A -> Data, h: All(A, Con{x, rest}, p)) -> p(x):
  (a, _) = h
  a

def all.tail(-A: Data, -x: A, -rest: List<&2, A>, -p: A -> Data, h: All(A, Con{x, rest}, p)) -> All(A, rest, p):
  (_, a) = h
  a

# one finds x itself in xs
def Has(~A: Data, ~cmp: A -> A -> Cmp, -xs: List<&2, A>, -x: A) -> Data:
  {Lk.Sorted.find(~A, ~cmp, xs, x) == Some{x} : Maybe<&2, A>}

# x comes before each of xs
def lows(~A: Data, ~cmp: A -> A -> Cmp,
  ~trans: @+a: A -> @+b: A -> @+c: A -> {cmp(a, b) == LT{} : Cmp} -> {cmp(b, c) == LT{} : Cmp} -> {cmp(a, c) == LT{} : Cmp},
  xs: List<&2, A>, +x: A, +h: Low(~A, ~cmp, x, xs), g: Is(~A, ~cmp, xs)) -> All(A, xs, y => {cmp(x, y) == LT{} : Cmp}):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+y, +rest}:
      (lo, ir) = g
      (h, lows(~A, ~cmp, ~trans, rest, x, low.trans(~A, ~cmp, ~trans, rest, y, x, lo, h), ir))

# what comes after x, the first of a list, is in the rest or not at all
def after(~A: Data, ~cmp: A -> A -> Cmp,
  ~flip: @+a: A -> @+b: A -> {cmp(b, a) == Ord.flip(cmp(a, b)) : Cmp},
  +x: A, +rest: List<&2, A>, +z: A, h: {cmp(x, z) == LT{} : Cmp}) -> {Lk.Sorted.find(~A, ~cmp, Con{x, rest}, z) == Lk.Sorted.find(~A, ~cmp, rest, z) : Maybe<&2, A>}:
  %Equal.sym(Cmp, cmp(z, x), GT{}, Equal.trans(Cmp, cmp(z, x), Ord.flip(cmp(x, z)), GT{}, flip(x, z), Equal.cong(Cmp, Cmp, k => Ord.flip(k), cmp(x, z), LT{}, h))) :
    {Lk.Sorted.find.if(A, _, x, u => Lk.Sorted.find(~A, ~cmp, rest, z)) == Lk.Sorted.find(~A, ~cmp, rest, z) : Maybe<&2, A>}
  {==}

def self.head(~A: Data, ~cmp: A -> A -> Cmp, ~refl: @+a: A -> {cmp(a, a) == EQ{} : Cmp}, +x: A, +rest: List<&2, A>) -> Has(~A, ~cmp, Con{x, rest}, x):
  %Equal.sym(Cmp, cmp(x, x), EQ{}, refl(x)) : {Lk.Sorted.find.if(A, _, x, u => Lk.Sorted.find(~A, ~cmp, rest, x)) == Some{x} : Maybe<&2, A>}
  {==}

def self.tail(~A: Data, ~cmp: A -> A -> Cmp,
  ~flip: @+a: A -> @+b: A -> {cmp(b, a) == Ord.flip(cmp(a, b)) : Cmp},
  zs: List<&2, A>, +x: A, +ys: List<&2, A>, l: All(A, zs, z => {cmp(x, z) == LT{} : Cmp}), h: All(A, zs, z => Has(~A, ~cmp, ys, z))) -> All(A, zs, z => Has(~A, ~cmp, Con{x, ys}, z)):
  match zs:
    case Nil{}:
      Unit{}
    case Con{+z, +rest}:
      (lz, lr) = l
      (hz, hr) = h
      (Equal.trans(Maybe<&2, A>, Lk.Sorted.find(~A, ~cmp, Con{x, ys}, z), Lk.Sorted.find(~A, ~cmp, ys, z), Some{z}, after(~A, ~cmp, ~flip, x, ys, z, lz), hz), self.tail(~A, ~cmp, ~flip, rest, x, ys, lr, hr))

# FACT: one finds each thing of a list in order
def self.all(~A: Data, ~cmp: A -> A -> Cmp,
  ~flip: @+a: A -> @+b: A -> {cmp(b, a) == Ord.flip(cmp(a, b)) : Cmp},
  ~trans: @+a: A -> @+b: A -> @+c: A -> {cmp(a, b) == LT{} : Cmp} -> {cmp(b, c) == LT{} : Cmp} -> {cmp(a, c) == LT{} : Cmp},
  ~refl: @+a: A -> {cmp(a, a) == EQ{} : Cmp},
  xs: List<&2, A>, h: Is(~A, ~cmp, xs)) -> All(A, xs, x => Has(~A, ~cmp, xs, x)):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      (lo, +hr) = h
      (self.head(~A, ~cmp, ~refl, x, rest), self.tail(~A, ~cmp, ~flip, rest, x, rest, lows(~A, ~cmp, ~trans, rest, x, lo, hr), self.all(~A, ~cmp, ~flip, ~trans, ~refl, rest, hr)))

def tails(~A: Data, ~cmp: A -> A -> Cmp,
  ~flip: @+a: A -> @+b: A -> {cmp(b, a) == Ord.flip(cmp(a, b)) : Cmp},
  zs: List<&2, A>, +x: A, +ys: List<&2, A>, l: All(A, zs, z => {cmp(x, z) == LT{} : Cmp}), h: All(A, zs, z => Has(~A, ~cmp, Con{x, ys}, z))) -> All(A, zs, z => Has(~A, ~cmp, ys, z)):
  match zs:
    case Nil{}:
      Unit{}
    case Con{+z, +rest}:
      (lz, lr) = l
      (hz, hr) = h
      ((%after(~A, ~cmp, ~flip, x, ys, z, lz) : {_ == Some{z} : Maybe<&2, A>}; hz), tails(~A, ~cmp, ~flip, rest, x, ys, lr, hr))

def head.eq(~A: Data, ~cmp: A -> A -> Cmp,
  ~flip: @+a: A -> @+b: A -> {cmp(b, a) == Ord.flip(cmp(a, b)) : Cmp},
  c: Cmp, +x: A, +y: A, +xs: List<&2, A>, +ys: List<&2, A>, e: {cmp(x, y) == c : Cmp}, hx: Has(~A, ~cmp, Con{y, ys}, x), hy: Has(~A, ~cmp, Con{x, xs}, y)) -> {y == x : A}:
  match c:
    case LT{}:
      K.none.some(A, {y == x : A}, x, (%e : {Lk.Sorted.find.if(A, _, y, u => Lk.Sorted.find(~A, ~cmp, ys, x)) == Some{x} : Maybe<&2, A>}; hx))
    case EQ{}:
      K.some.inj(A, y, x, (%e : {Lk.Sorted.find.if(A, _, y, u => Lk.Sorted.find(~A, ~cmp, ys, x)) == Some{x} : Maybe<&2, A>}; hx))
    case GT{}:
      +yx = Equal.trans(Cmp, cmp(y, x), Ord.flip(cmp(x, y)), LT{}, flip(x, y), Equal.cong(Cmp, Cmp, k => Ord.flip(k), cmp(x, y), GT{}, e))
      K.none.some(A, {y == x : A}, y, (%yx : {Lk.Sorted.find.if(A, _, x, u => Lk.Sorted.find(~A, ~cmp, xs, y)) == Some{y} : Maybe<&2, A>}; hy))

# FACT: two lists in order in which one finds the same things are one list
def ext(~A: Data, ~cmp: A -> A -> Cmp,
  ~flip: @+a: A -> @+b: A -> {cmp(b, a) == Ord.flip(cmp(a, b)) : Cmp},
  ~trans: @+a: A -> @+b: A -> @+c: A -> {cmp(a, b) == LT{} : Cmp} -> {cmp(b, c) == LT{} : Cmp} -> {cmp(a, c) == LT{} : Cmp},
  xs: List<&2, A>, ys: List<&2, A>, ix: Is(~A, ~cmp, xs), iy: Is(~A, ~cmp, ys), hx: All(A, xs, x => Has(~A, ~cmp, ys, x)), hy: All(A, ys, y => Has(~A, ~cmp, xs, y))) -> {xs == ys : List<&2, A>}:
  match xs ys:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+y, +ys2}:
      (h, _) = hy
      K.none.some(A, {Nil{} == Con{y, ys2} : List<&2, A>}, y, h)
    case Con{+x, +xs2} Nil{}:
      (h, _) = hx
      K.none.some(A, {Con{x, xs2} == Nil{} : List<&2, A>}, x, h)
    case Con{+x, +xs2} Con{+y, +ys2}:
      (+lx, +ix2) = ix
      (+ly, +iy2) = iy
      (hx1, hx2) = hx
      (hy1, hy2) = hy
      +e = head.eq(~A, ~cmp, ~flip, cmp(x, y), x, y, xs2, ys2, {==}, hx1, hy1)
      %Equal.sym(A, y, x, e) : {Con{x, xs2} == Con{_, ys2} : List<&2, A>}
      Equal.cong(List<&2, A>, List<&2, A>, l => Con{x, l}, xs2, ys2, ext(~A, ~cmp, ~flip, ~trans, xs2, ys2, ix2, iy2,
        tails(~A, ~cmp, ~flip, xs2, x, ys2, lows(~A, ~cmp, ~trans, xs2, x, lx, ix2), (%e : All(A, xs2, z => Has(~A, ~cmp, Con{_, ys2}, z)); hx2)),
        tails(~A, ~cmp, ~flip, ys2, x, xs2, lows(~A, ~cmp, ~trans, ys2, x, (%e : Low(~A, ~cmp, _, ys2); ly), iy2), hy2)))
