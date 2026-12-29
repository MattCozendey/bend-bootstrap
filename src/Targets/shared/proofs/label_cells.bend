# Link: the labels of a program
# =============================
#
# The labels after a list of operations, each of which says that one object more or less
# uses a name. For the bits of a hash one finds each name in use that has them, with how
# many objects use it (at.find). The others are the names in use that are not the first
# ones with their bits (others.find). So two lists of operations that count the same uses
# give the same labels (at.same, others.same).

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Shared/proofs/kit.bend as K
import ../label.bend as Lb
import ./label_names.bend as O
import ./label_sorted.bend as S
import ../../../Shared/proofs/order.bend as Ord1

def is.eq(c: Cmp, h: {Cmp.is_eq(c) == True{} : Bool}) -> {c == EQ{} : Cmp}:
  match c:
    case LT{}:
      K.ff({LT{} == EQ{} : Cmp}, h)
    case EQ{}:
      {==}
    case GT{}:
      K.ff({GT{} == EQ{} : Cmp}, h)

def Name() -> Data:
  List<&2, Word(8n)>

def Names() -> Data:
  List<&2, Name()>

def Uses() -> Data:
  List<&2, Lb.Use>

# Tries by numbers
# ----------------

def same.hash(b: Bool, -j: Name(), -k: Name(), h: {Nm.Same.if(b, j, k) == True{} : Bool}) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      h

def u32.is(+a: U32, +b: U32, h: {U32.is_eq(a, b) == True{} : Bool}) -> {a == b : U32}:
  Ord1.u32.eq(a, b, is.eq(U32.cmp(a, b), h))

def far.has(+i: U32, +l: Name(), +h: U32, +g: U32, eh: {Nm.Node.has(i, l, h, Nil{}) == True{} : Bool}, hg: {U32.is_eq(h, g) == False{} : Bool}) -> {Nm.Node.has(i, l, g, Nil{}) == False{} : Bool}:
  %Equal.sym(U32, i, h, u32.is(i, h, same.hash(U32.is_eq(i, h), l, Nil{}, eh))) : {Nm.Same.if(U32.is_eq(_, g), l, Nil{}) == False{} : Bool}
  %Equal.sym(Bool, U32.is_eq(h, g), False{}, hg) : {Nm.Same.if(_, l, Nil{}) == False{} : Bool}
  {==}

def far.node(-V: Data, has: Bool, zero: Bool, +i: U32, +l: Name(), -u: Maybe<&2, V>, -lo: Nm.Trie<V>, -hi: Nm.Trie<V>, -b: U32, +h: U32, -v: Maybe<&2, V>, +c: U32, +g: U32,
  eh: {Nm.Node.has(i, l, h, Nil{}) == has : Bool}, hg: {U32.is_eq(h, g) == False{} : Bool},
  pl: {Nm.Trie.find(V, Nm.Trie.put(V, lo, U32.shr(b), h, Nil{}, v), U32.shr(c), g, Nil{}) == Nm.Trie.find(V, lo, U32.shr(c), g, Nil{}) : Maybe<&2, V>},
  ph: {Nm.Trie.find(V, Nm.Trie.put(V, hi, U32.shr(b), h, Nil{}, v), U32.shr(c), g, Nil{}) == Nm.Trie.find(V, hi, U32.shr(c), g, Nil{}) : Maybe<&2, V>}) ->
  {Nm.Trie.find(V, Nm.Put.if(V, has, zero, x => Nm.Trie.node{i, l, v, lo, hi}, x => Nm.Trie.node{i, l, u, Nm.Trie.put(V, lo, U32.shr(b), h, Nil{}, v), hi}, x => Nm.Trie.node{i, l, u, lo, Nm.Trie.put(V, hi, U32.shr(b), h, Nil{}, v)}), c, g, Nil{}) ==
    Nm.Trie.find(V, Nm.Trie.node{i, l, u, lo, hi}, c, g, Nil{}) : Maybe<&2, V>}:
  match has zero:
    case True{} _:
      %Equal.sym(Bool, Nm.Node.has(i, l, g, Nil{}), False{}, far.has(i, l, h, g, eh, hg)) :
        {Nm.Find.if(V, _, Nm.Bit.is_zero(c), v, x => Nm.Trie.find(V, lo, U32.shr(c), g, Nil{}), x => Nm.Trie.find(V, hi, U32.shr(c), g, Nil{})) == Nm.Find.if(V, _, Nm.Bit.is_zero(c), u, x => Nm.Trie.find(V, lo, U32.shr(c), g, Nil{}), x => Nm.Trie.find(V, hi, U32.shr(c), g, Nil{})) : Maybe<&2, V>}
      Np.fi.skip(V, Nm.Bit.is_zero(c), v, u, Nm.Trie.find(V, lo, U32.shr(c), g, Nil{}), Nm.Trie.find(V, hi, U32.shr(c), g, Nil{}))
    case False{} True{}:
      Np.fi.lo(V, Nm.Node.has(i, l, g, Nil{}), Nm.Bit.is_zero(c), u, Nm.Trie.find(V, Nm.Trie.put(V, lo, U32.shr(b), h, Nil{}, v), U32.shr(c), g, Nil{}), Nm.Trie.find(V, lo, U32.shr(c), g, Nil{}), Nm.Trie.find(V, hi, U32.shr(c), g, Nil{}), pl)
    case False{} False{}:
      Np.fi.hi(V, Nm.Node.has(i, l, g, Nil{}), Nm.Bit.is_zero(c), u, Nm.Trie.find(V, Nm.Trie.put(V, hi, U32.shr(b), h, Nil{}, v), U32.shr(c), g, Nil{}), Nm.Trie.find(V, hi, U32.shr(c), g, Nil{}), Nm.Trie.find(V, lo, U32.shr(c), g, Nil{}), ph)

# the value of another number stays
def find.far(-V: Data, t: Nm.Trie<V>, +b: U32, +c: U32, +h: U32, +v: Maybe<&2, V>, +g: U32, +hg: {U32.is_eq(h, g) == False{} : Bool}) ->
  {Nm.Trie.find(V, Nm.Trie.put(V, t, b, h, Nil{}, v), c, g, Nil{}) == Nm.Trie.find(V, t, c, g, Nil{}) : Maybe<&2, V>}:
  match t:
    case Nm.Trie.empty{}:
      %Equal.sym(Bool, U32.is_eq(h, g), False{}, hg) : {Nm.Find.if(V, Nm.Same.if(_, Nil{}, Nil{}), Nm.Bit.is_zero(c), v, x => None{}, x => None{}) == None{} : Maybe<&2, V>}
      Np.fi.none(V, Nm.Bit.is_zero(c), v)
    case Nm.Trie.node{+i, +l, +u, +lo, +hi}:
      far.node(V, Nm.Node.has(i, l, h, Nil{}), Nm.Bit.is_zero(b), i, l, u, lo, hi, b, h, v, c, g, {==}, hg,
        find.far(V, lo, U32.shr(b), U32.shr(c), h, v, g, hg), find.far(V, hi, U32.shr(b), U32.shr(c), h, v, g, hg))

# The labels with some bits
# -------------------------

def at.near(ls: Lb.Labels, +c: U32, -us: Uses(), +vs: Uses()) -> {Lb.Labels.at(Lb.Labels.put(c, us, vs, ls), c) == vs : Uses()}:
  match ls:
    case Lb.Labels{+cs, _}:
      Equal.cong(Maybe<&2, Uses()>, Uses(), m => Maybe.default(&2, Uses(), m, Nil{}), Nm.Trie.find(Uses(), Nm.Trie.put(Uses(), cs, c, c, Nil{}, Some{vs}), c, c, Nil{}), Some{vs}, Np.find.same(Uses(), cs, c, c, Nil{}, Some{vs}))

def at.far(ls: Lb.Labels, +c: U32, -us: Uses(), +vs: Uses(), +d: U32, h: {U32.is_eq(c, d) == False{} : Bool}) -> {Lb.Labels.at(Lb.Labels.put(c, us, vs, ls), d) == Lb.Labels.at(ls, d) : Uses()}:
  match ls:
    case Lb.Labels{+cs, _}:
      Equal.cong(Maybe<&2, Uses()>, Uses(), m => Maybe.default(&2, Uses(), m, Nil{}), Nm.Trie.find(Uses(), Nm.Trie.put(Uses(), cs, c, c, Nil{}, Some{vs}), d, d, Nil{}), Nm.Trie.find(Uses(), cs, d, d, Nil{}), find.far(Uses(), cs, c, d, c, Some{vs}, d, h))

# Operations
# ----------

type Op is Data:
  # one object more, or one less, uses the name k
  Op.more{k: List<&2, Word(8n)>}
  Op.less{k: List<&2, Word(8n)>}

def Ops() -> Data:
  List<&2, Op>

def Op.name(o: Op) -> Name():
  match o:
    case Op.more{k}:
      k
    case Op.less{k}:
      k

# the bits of the name k
def Cell(k: Name()) -> U32:
  Lb.Label.cell(Nm.Name.hash(k))

def Do(o: Op, +ls: Lb.Labels) -> Lb.Labels:
  match o:
    case Op.more{+k}:
      Lb.Label.more(Cell(k), k, ls)
    case Op.less{+k}:
      Lb.Label.less(Cell(k), k, ls)

# the labels after the operations os, the last of which comes first
def Run(os: Ops()) -> Lb.Labels:
  match os:
    case Nil{}:
      Lb.Labels.none()
    case Con{o, rest}:
      Do(o, Run(rest))

# what the uses with the bits of o are after it
def New(o: Op, +us: Uses()) -> Uses():
  match o:
    case Op.more{k}:
      Lb.Uses.more(us, k)
    case Op.less{k}:
      Lb.Uses.less(us, k)

def do.is(o: Op, +ls: Lb.Labels) -> {Do(o, ls) == Lb.Labels.put(Cell(Op.name(o)), Lb.Labels.at(ls, Cell(Op.name(o))), New(o, Lb.Labels.at(ls, Cell(Op.name(o)))), ls) : Lb.Labels}:
  match o:
    case Op.more{_}:
      {==}
    case Op.less{_}:
      {==}

# b: whether c are the bits of o
def At(b: Bool, o: Op, +us: Uses()) -> Uses():
  match b:
    case True{}:
      New(o, us)
    case False{}:
      us

def at.if(b: Bool, +o: Op, +ls: Lb.Labels, +c: U32, +e: {U32.is_eq(Cell(Op.name(o)), c) == b : Bool}) -> {Lb.Labels.at(Do(o, ls), c) == At(b, o, Lb.Labels.at(ls, c)) : Uses()}:
  match b:
    case True{}:
      %u32.is(Cell(Op.name(o)), c, e) : {Lb.Labels.at(Do(o, ls), _) == New(o, Lb.Labels.at(ls, _)) : Uses()}
      %Equal.sym(Lb.Labels, Do(o, ls), Lb.Labels.put(Cell(Op.name(o)), Lb.Labels.at(ls, Cell(Op.name(o))), New(o, Lb.Labels.at(ls, Cell(Op.name(o)))), ls), do.is(o, ls)) :
        {Lb.Labels.at(_, Cell(Op.name(o))) == New(o, Lb.Labels.at(ls, Cell(Op.name(o)))) : Uses()}
      at.near(ls, Cell(Op.name(o)), Lb.Labels.at(ls, Cell(Op.name(o))), New(o, Lb.Labels.at(ls, Cell(Op.name(o)))))
    case False{}:
      %Equal.sym(Lb.Labels, Do(o, ls), Lb.Labels.put(Cell(Op.name(o)), Lb.Labels.at(ls, Cell(Op.name(o))), New(o, Lb.Labels.at(ls, Cell(Op.name(o)))), ls), do.is(o, ls)) :
        {Lb.Labels.at(_, c) == Lb.Labels.at(ls, c) : Uses()}
      at.far(ls, Cell(Op.name(o)), Lb.Labels.at(ls, Cell(Op.name(o))), New(o, Lb.Labels.at(ls, Cell(Op.name(o)))), c, e)

def Near(o: Op, c: U32) -> Bool:
  U32.is_eq(Cell(Op.name(o)), c)

# FACT: the uses with the bits c after the operation o
def at.do(+o: Op, +ls: Lb.Labels, +c: U32) -> {Lb.Labels.at(Do(o, ls), c) == At(Near(o, c), o, Lb.Labels.at(ls, c)) : Uses()}:
  at.if(Near(o, c), o, ls, c, {==})

# Lists with one thing more or less
# ---------------------------------

def set.all.if(-A: Data, c: Cmp, +x: A, +y: A, +rest: List<&2, A>, -s: List<&2, A>, -p: A -> Data, hx: p(x), hy: p(y), hr: S.All(A, rest, p), hs: S.All(A, s, p)) -> S.All(A, Lb.Sorted.set.if(A, c, x, y, rest, u => s), p):
  match c:
    case LT{}:
      (hx, (hy, hr))
    case EQ{}:
      (hx, hr)
    case GT{}:
      (hy, hs)

# what holds of x and of all of xs holds of all of xs with x
def set.all(~A: Data, ~cmp: A -> A -> Cmp, xs: List<&2, A>, +x: A, -p: A -> Data, +hx: p(x), h: S.All(A, xs, p)) -> S.All(A, Lb.Sorted.set(~A, ~cmp, xs, x), p):
  match xs:
    case Nil{}:
      (hx, Unit{})
    case Con{+y, +rest}:
      (hy, +hr) = h
      set.all.if(A, cmp(x, y), x, y, rest, Lb.Sorted.set(~A, ~cmp, rest, x), p, hx, hy, hr, set.all(~A, ~cmp, rest, x, p, hx, hr))

def cut.all.if(-A: Data, c: Cmp, +y: A, +rest: List<&2, A>, -s: List<&2, A>, -p: A -> Data, hy: p(y), hr: S.All(A, rest, p), hs: S.All(A, s, p)) -> S.All(A, Lb.Sorted.cut.if(A, c, y, rest, u => s), p):
  match c:
    case LT{}:
      (hy, hr)
    case EQ{}:
      hr
    case GT{}:
      (hy, hs)

def cut.all(~A: Data, ~cmp: A -> A -> Cmp, xs: List<&2, A>, +x: A, -p: A -> Data, h: S.All(A, xs, p)) -> S.All(A, Lb.Sorted.cut(~A, ~cmp, xs, x), p):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+y, +rest}:
      (hy, +hr) = h
      cut.all.if(A, cmp(x, y), y, rest, Lb.Sorted.cut(~A, ~cmp, rest, x), p, hy, hr, cut.all(~A, ~cmp, rest, x, p, hr))

# Uses in their order
# -------------------

def Use.name(u: Lb.Use) -> Name():
  match u:
    case Lb.Use{k, _}:
      k

def use.flip(+a: Lb.Use, +b: Lb.Use) -> {Lb.Use.cmp(b, a) == Ord1.flip(Lb.Use.cmp(a, b)) : Cmp}:
  match a b:
    case Lb.Use{+j, _} Lb.Use{+k, _}:
      O.name.flip(j, k)

def use.trans(+a: Lb.Use, +b: Lb.Use, +c: Lb.Use, h: {Lb.Use.cmp(a, b) == LT{} : Cmp}, g: {Lb.Use.cmp(b, c) == LT{} : Cmp}) -> {Lb.Use.cmp(a, c) == LT{} : Cmp}:
  match a b c:
    case Lb.Use{+i, _} Lb.Use{+j, _} Lb.Use{+k, _}:
      O.name.trans(i, j, k, h, g)

def use.same(+a: Lb.Use, +b: Lb.Use, +c: Lb.Use, h: {Lb.Use.cmp(a, b) == EQ{} : Cmp}) -> {Lb.Use.cmp(c, a) == Lb.Use.cmp(c, b) : Cmp}:
  match a b c:
    case Lb.Use{+j, _} Lb.Use{+k, _} Lb.Use{+i, _}:
      Equal.sym(Cmp, Lb.Name.cmp(i, k), Lb.Name.cmp(i, j), O.name.same.r(j, k, i, h))

def name.same(+a: Name(), +b: Name(), +c: Name(), h: {Lb.Name.cmp(a, b) == EQ{} : Cmp}) -> {Lb.Name.cmp(c, a) == Lb.Name.cmp(c, b) : Cmp}:
  Equal.sym(Cmp, Lb.Name.cmp(c, b), Lb.Name.cmp(c, a), O.name.same.r(a, b, c, h))

def name.flip(+a: Name(), +b: Name()) -> {Lb.Name.cmp(b, a) == Ord1.flip(Lb.Name.cmp(a, b)) : Cmp}:
  O.name.flip(a, b)

def name.trans(+a: Name(), +b: Name(), +c: Name(), h: {Lb.Name.cmp(a, b) == LT{} : Cmp}, g: {Lb.Name.cmp(b, c) == LT{} : Cmp}) -> {Lb.Name.cmp(a, c) == LT{} : Cmp}:
  O.name.trans(a, b, c, h, g)

# whether the uses us are in their order
def Is(us: Uses()) -> Data:
  S.Is(~Lb.Use, ~Lb.Use.cmp, us)

# the use of k by n objects takes the place of the one before
def Put(+us: Uses(), +k: Name(), n: Nat) -> Uses():
  match n:
    case 0n:
      Lb.Sorted.cut(~Lb.Use, ~Lb.Use.cmp, us, Lb.Use{k, 0n})
    case 1n++p:
      Lb.Sorted.set(~Lb.Use, ~Lb.Use.cmp, us, Lb.Use{k, 1n+p})

# the use of k by n objects
def Seen(k: Name(), n: Nat) -> Maybe<&2, Lb.Use>:
  match n:
    case 0n:
      None{}
    case 1n+p:
      Some{Lb.Use{k, 1n+p}}

def Look(us: Uses(), +k: Name()) -> Maybe<&2, Lb.Use>:
  Lb.Sorted.find(~Lb.Use, ~Lb.Use.cmp, us, Lb.Use{k, 0n})

def put.look(+us: Uses(), +j: Name(), n: Nat, +k: Name(), h: Is(us)) -> {Look(Put(us, j, n), k) == S.At(Lb.Use, Lb.Name.cmp(k, j), Seen(j, n), Look(us, k)) : Maybe<&2, Lb.Use>}:
  match n:
    case 0n:
      S.cut.find(~Lb.Use, ~Lb.Use.cmp, ~use.flip, ~use.trans, ~use.same, us, Lb.Use{j, 0n}, Lb.Use{k, 0n}, h)
    case 1n++p:
      S.set.find(~Lb.Use, ~Lb.Use.cmp, ~use.flip, ~use.trans, ~use.same, us, Lb.Use{j, 1n+p}, Lb.Use{k, 0n})

# Counts
# ------

# one less, if there is one
def Less(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

# n uses after the operation o
def After(o: Op, n: Nat) -> Nat:
  match o:
    case Op.more{_}:
      1n+n
    case Op.less{_}:
      Less(n)

def Pick(c: Cmp, a: Nat, b: Nat) -> Nat:
  match c:
    case EQ{}:
      a
    case LT{}:
      b
    case GT{}:
      b

# how many objects use k after the operations os
def Count(os: Ops(), +k: Name()) -> Nat:
  match os:
    case Nil{}:
      0n
    case Con{+o, rest}:
      +n = Count(rest, k)
      Pick(Lb.Name.cmp(k, Op.name(o)), After(o, n), n)

def more.if(n: Nat, +us: Uses(), +k: Name(), e: {Look(us, k) == Seen(k, n) : Maybe<&2, Lb.Use>}) -> {Lb.Uses.more(us, k) == Put(us, k, 1n+n) : Uses()}:
  match n:
    case 0n:
      %Equal.sym(Maybe<&2, Lb.Use>, Look(us, k), None{}, e) : {Lb.Sorted.set(~Lb.Use, ~Lb.Use.cmp, us, Lb.Use.more(_, k)) == Put(us, k, 1n) : Uses()}
      {==}
    case 1n++p:
      %Equal.sym(Maybe<&2, Lb.Use>, Look(us, k), Some{Lb.Use{k, 1n+p}}, e) : {Lb.Sorted.set(~Lb.Use, ~Lb.Use.cmp, us, Lb.Use.more(_, k)) == Put(us, k, 1n+(1n+p)) : Uses()}
      {==}

def less.if(n: Nat, +us: Uses(), +k: Name(), e: {Look(us, k) == Seen(k, n) : Maybe<&2, Lb.Use>}) -> {Lb.Uses.less(us, k) == Put(us, k, Less(n)) : Uses()}:
  match n:
    case 0n:
      %Equal.sym(Maybe<&2, Lb.Use>, Look(us, k), None{}, e) : {Lb.Uses.less.if(_, us, k) == Put(us, k, 0n) : Uses()}
      {==}
    case 1n+0n:
      %Equal.sym(Maybe<&2, Lb.Use>, Look(us, k), Some{Lb.Use{k, 1n}}, e) : {Lb.Uses.less.if(_, us, k) == Put(us, k, 0n) : Uses()}
      {==}
    case 1n+(1n++p):
      %Equal.sym(Maybe<&2, Lb.Use>, Look(us, k), Some{Lb.Use{k, 1n+(1n+p)}}, e) : {Lb.Uses.less.if(_, us, k) == Put(us, k, 1n+p) : Uses()}
      {==}

# what an operation does, when n objects used the name before
def new.is(o: Op, +n: Nat, +us: Uses(), e: {Look(us, Op.name(o)) == Seen(Op.name(o), n) : Maybe<&2, Lb.Use>}) -> {New(o, us) == Put(us, Op.name(o), After(o, n)) : Uses()}:
  match o:
    case Op.more{+k}:
      more.if(n, us, k, e)
    case Op.less{+k}:
      less.if(n, us, k, e)

# What there is after some operations
# -----------------------------------

def less.is.if(m: Maybe<&2, Lb.Use>, +us: Uses(), +k: Name(), h: Is(us)) -> Is(Lb.Uses.less.if(m, us, k)):
  match m:
    case None{}:
      S.cut.is(~Lb.Use, ~Lb.Use.cmp, ~use.trans, us, Lb.Use{k, 0n}, h)
    case Some{Lb.Use{_, 0n}}:
      S.cut.is(~Lb.Use, ~Lb.Use.cmp, ~use.trans, us, Lb.Use{k, 0n}, h)
    case Some{Lb.Use{_, 1n+0n}}:
      S.cut.is(~Lb.Use, ~Lb.Use.cmp, ~use.trans, us, Lb.Use{k, 0n}, h)
    case Some{Lb.Use{_, 1n+(1n++p)}}:
      S.set.is(~Lb.Use, ~Lb.Use.cmp, ~use.flip, ~use.same, us, Lb.Use{k, 1n+p}, h)

def new.order(o: Op, +us: Uses(), h: Is(us)) -> Is(New(o, us)):
  match o:
    case Op.more{+k}:
      S.set.is(~Lb.Use, ~Lb.Use.cmp, ~use.flip, ~use.same, us, Lb.Use.more(Look(us, k), k), h)
    case Op.less{+k}:
      less.is.if(Look(us, k), us, k, h)

def order.if(b: Bool, +o: Op, +us: Uses(), h: Is(us)) -> Is(At(b, o, us)):
  match b:
    case True{}:
      new.order(o, us, h)
    case False{}:
      h

# FACT: the uses with the bits c are in their order
def at.is(os: Ops(), +c: U32) -> Is(Lb.Labels.at(Run(os), c)):
  match os:
    case Nil{}:
      Unit{}
    case Con{+o, +rest}:
      %Equal.sym(Uses(), Lb.Labels.at(Do(o, Run(rest)), c), At(Near(o, c), o, Lb.Labels.at(Run(rest), c)), at.do(o, Run(rest), c)) : Is(_)
      order.if(Near(o, c), o, Lb.Labels.at(Run(rest), c), at.is(rest, c))

# the name of the use u has the bits c
def Has(c: U32, u: Lb.Use) -> Data:
  {Cell(Use.name(u)) == c : U32}

def Fit(+c: U32, us: Uses()) -> Data:
  S.All(Lb.Use, us, u => Has(c, u))

def more.name(m: Maybe<&2, Lb.Use>, -k: Name()) -> {Use.name(Lb.Use.more(m, k)) == k : Name()}:
  match m:
    case Some{Lb.Use{_, _}}:
      {==}
    case None{}:
      {==}

def less.fit(m: Maybe<&2, Lb.Use>, +us: Uses(), +k: Name(), +c: U32, e: {Cell(k) == c : U32}, h: Fit(c, us)) -> Fit(c, Lb.Uses.less.if(m, us, k)):
  match m:
    case None{}:
      cut.all(~Lb.Use, ~Lb.Use.cmp, us, Lb.Use{k, 0n}, u => Has(c, u), h)
    case Some{Lb.Use{_, 0n}}:
      cut.all(~Lb.Use, ~Lb.Use.cmp, us, Lb.Use{k, 0n}, u => Has(c, u), h)
    case Some{Lb.Use{_, 1n+0n}}:
      cut.all(~Lb.Use, ~Lb.Use.cmp, us, Lb.Use{k, 0n}, u => Has(c, u), h)
    case Some{Lb.Use{_, 1n+(1n++p)}}:
      set.all(~Lb.Use, ~Lb.Use.cmp, us, Lb.Use{k, 1n+p}, u => Has(c, u), e, h)

def new.fit(o: Op, +us: Uses(), +c: U32, e: {Cell(Op.name(o)) == c : U32}, h: Fit(c, us)) -> Fit(c, New(o, us)):
  match o:
    case Op.more{+k}:
      set.all(~Lb.Use, ~Lb.Use.cmp, us, Lb.Use.more(Look(us, k), k), u => Has(c, u), (%Equal.sym(Name(), Use.name(Lb.Use.more(Look(us, k), k)), k, more.name(Look(us, k), k)) : {Cell(_) == c : U32}; e), h)
    case Op.less{+k}:
      less.fit(Look(us, k), us, k, c, e, h)

def fit.if(b: Bool, +o: Op, +us: Uses(), +c: U32, e: {Near(o, c) == b : Bool}, h: Fit(c, us)) -> Fit(c, At(b, o, us)):
  match b:
    case True{}:
      new.fit(o, us, c, u32.is(Cell(Op.name(o)), c, e), h)
    case False{}:
      h

# FACT: all of them have the bits c
def at.fit(os: Ops(), +c: U32) -> Fit(c, Lb.Labels.at(Run(os), c)):
  match os:
    case Nil{}:
      Unit{}
    case Con{+o, +rest}:
      %Equal.sym(Uses(), Lb.Labels.at(Do(o, Run(rest)), c), At(Near(o, c), o, Lb.Labels.at(Run(rest), c)), at.do(o, Run(rest), c)) : Fit(c, _)
      fit.if(Near(o, c), o, Lb.Labels.at(Run(rest), c), c, {==}, at.fit(rest, c))

def pick.near(c: Cmp, +o: Op, +r: Ops(), +k: Name(), ec: {Lb.Name.cmp(k, Op.name(o)) == c : Cmp}) ->
  {S.At(Lb.Use, c, Seen(Op.name(o), After(o, Count(r, Op.name(o)))), Seen(k, Count(r, k))) == Seen(k, Pick(c, After(o, Count(r, k)), Count(r, k))) : Maybe<&2, Lb.Use>}:
  match c:
    case EQ{}:
      %O.name.eq(k, Op.name(o), ec) : {Seen(_, After(o, Count(r, _))) == Seen(k, After(o, Count(r, k))) : Maybe<&2, Lb.Use>}
      {==}
    case LT{}:
      {==}
    case GT{}:
      {==}

def pick.far(c: Cmp, +o: Op, +r: Ops(), +k: Name(), ec: {Lb.Name.cmp(k, Op.name(o)) == c : Cmp}, h: {Near(o, Cell(k)) == False{} : Bool}) ->
  {Seen(k, Count(r, k)) == Seen(k, Pick(c, After(o, Count(r, k)), Count(r, k))) : Maybe<&2, Lb.Use>}:
  match c:
    case EQ{}:
      K.ft({Seen(k, Count(r, k)) == Seen(k, After(o, Count(r, k))) : Maybe<&2, Lb.Use>},
        (%Np.u32.refl(Cell(k)) : {_ == False{} : Bool}; (%Equal.sym(Name(), k, Op.name(o), O.name.eq(k, Op.name(o), ec)) : {U32.is_eq(Cell(_), Cell(k)) == False{} : Bool}; h) : {True{} == False{} : Bool}))
    case LT{}:
      {==}
    case GT{}:
      {==}

def find.if(b: Bool, +o: Op, +r: Ops(), +k: Name(), +eb: {Near(o, Cell(k)) == b : Bool},
  e: {Look(Lb.Labels.at(Run(r), Cell(Op.name(o))), Op.name(o)) == Seen(Op.name(o), Count(r, Op.name(o))) : Maybe<&2, Lb.Use>}, g: {Look(Lb.Labels.at(Run(r), Cell(k)), k) == Seen(k, Count(r, k)) : Maybe<&2, Lb.Use>}) ->
  {Look(At(b, o, Lb.Labels.at(Run(r), Cell(k))), k) == Seen(k, Pick(Lb.Name.cmp(k, Op.name(o)), After(o, Count(r, k)), Count(r, k))) : Maybe<&2, Lb.Use>}:
  match b:
    case True{}:
      +us = Lb.Labels.at(Run(r), Cell(k))
      +j = Op.name(o)
      +v = After(o, Count(r, j))
      %Equal.sym(Uses(), New(o, us), Put(us, j, v), new.is(o, Count(r, j), us, (%u32.is(Cell(j), Cell(k), eb) : {Look(Lb.Labels.at(Run(r), _), j) == Seen(j, Count(r, j)) : Maybe<&2, Lb.Use>}; e))) :
        {Look(_, k) == Seen(k, Pick(Lb.Name.cmp(k, j), After(o, Count(r, k)), Count(r, k))) : Maybe<&2, Lb.Use>}
      %Equal.sym(Maybe<&2, Lb.Use>, Look(Put(us, j, v), k), S.At(Lb.Use, Lb.Name.cmp(k, j), Seen(j, v), Look(us, k)), put.look(us, j, v, k, at.is(r, Cell(k)))) :
        {_ == Seen(k, Pick(Lb.Name.cmp(k, j), After(o, Count(r, k)), Count(r, k))) : Maybe<&2, Lb.Use>}
      %Equal.sym(Maybe<&2, Lb.Use>, Look(us, k), Seen(k, Count(r, k)), g) :
        {S.At(Lb.Use, Lb.Name.cmp(k, j), Seen(j, v), _) == Seen(k, Pick(Lb.Name.cmp(k, j), After(o, Count(r, k)), Count(r, k))) : Maybe<&2, Lb.Use>}
      pick.near(Lb.Name.cmp(k, j), o, r, k, {==})
    case False{}:
      Equal.trans(Maybe<&2, Lb.Use>, Look(Lb.Labels.at(Run(r), Cell(k)), k), Seen(k, Count(r, k)), Seen(k, Pick(Lb.Name.cmp(k, Op.name(o)), After(o, Count(r, k)), Count(r, k))), g, pick.far(Lb.Name.cmp(k, Op.name(o)), o, r, k, {==}, eb))

# FACT: one finds each name in use at its bits, with how many objects use it
def at.find(os: Ops(), +k: Name()) -> {Look(Lb.Labels.at(Run(os), Cell(k)), k) == Seen(k, Count(os, k)) : Maybe<&2, Lb.Use>}:
  match os:
    case Nil{}:
      {==}
    case Con{+o, +rest}:
      %Equal.sym(Uses(), Lb.Labels.at(Do(o, Run(rest)), Cell(k)), At(Near(o, Cell(k)), o, Lb.Labels.at(Run(rest), Cell(k))), at.do(o, Run(rest), Cell(k))) : {Look(_, k) == Seen(k, Count(Con{o, rest}, k)) : Maybe<&2, Lb.Use>}
      find.if(Near(o, Cell(k)), o, rest, k, {==}, at.find(rest, Op.name(o)), at.find(rest, k))

# The other names
# ---------------

def Mem(js: Names(), +k: Name()) -> Bool:
  match js:
    case Nil{}:
      False{}
    case Con{j, rest}:
      Bool.or(Cmp.is_eq(Lb.Name.cmp(k, j)), Mem(rest, k))

# k itself, when it is there
def Also(b: Bool, k: Name(), m: Maybe<&2, Name()>) -> Maybe<&2, Name()>:
  match b:
    case True{}:
      Some{k}
    case False{}:
      m

# m, but not k
def But(b: Bool, m: Maybe<&2, Name()>) -> Maybe<&2, Name()>:
  match b:
    case True{}:
      None{}
    case False{}:
      m

def Find(ks: Names(), +k: Name()) -> Maybe<&2, Name()>:
  Lb.Sorted.find(~Name(), ~Lb.Name.cmp, ks, k)

def Ord(ks: Names()) -> Data:
  S.Is(~Name(), ~Lb.Name.cmp, ks)

def sets.at(c: Cmp, b: Bool, +j: Name(), +k: Name(), -m: Maybe<&2, Name()>, ec: {Lb.Name.cmp(k, j) == c : Cmp}) -> {S.At(Name(), c, Some{j}, Also(b, k, m)) == Also(Bool.or(Cmp.is_eq(c), b), k, m) : Maybe<&2, Name()>}:
  match c:
    case EQ{}:
      %O.name.eq(k, j, ec) : {Some{_} == Some{k} : Maybe<&2, Name()>}
      {==}
    case LT{}:
      {==}
    case GT{}:
      {==}

def sets.find(js: Names(), +ks: Names(), +k: Name()) -> {Find(Lb.Names.sets(js, ks), k) == Also(Mem(js, k), k, Find(ks, k)) : Maybe<&2, Name()>}:
  match js:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      Equal.trans(Maybe<&2, Name()>, Find(Lb.Names.sets(Con{j, rest}, ks), k), S.At(Name(), Lb.Name.cmp(k, j), Some{j}, Find(Lb.Names.sets(rest, ks), k)), Also(Mem(Con{j, rest}, k), k, Find(ks, k)),
        S.set.find(~Name(), ~Lb.Name.cmp, ~name.flip, ~name.trans, ~name.same, Lb.Names.sets(rest, ks), j, k),
        (%Equal.sym(Maybe<&2, Name()>, Find(Lb.Names.sets(rest, ks), k), Also(Mem(rest, k), k, Find(ks, k)), sets.find(rest, ks, k)) : {S.At(Name(), Lb.Name.cmp(k, j), Some{j}, _) == Also(Mem(Con{j, rest}, k), k, Find(ks, k)) : Maybe<&2, Name()>};
         sets.at(Lb.Name.cmp(k, j), Mem(rest, k), j, k, Find(ks, k), {==})))

def sets.is(js: Names(), +ks: Names(), h: Ord(ks)) -> Ord(Lb.Names.sets(js, ks)):
  match js:
    case Nil{}:
      h
    case Con{+j, +rest}:
      S.set.is(~Name(), ~Lb.Name.cmp, ~name.flip, ~name.same, Lb.Names.sets(rest, ks), j, sets.is(rest, ks, h))

def cuts.is(js: Names(), +ks: Names(), h: Ord(ks)) -> Ord(Lb.Names.cuts(js, ks)):
  match js:
    case Nil{}:
      h
    case Con{+j, +rest}:
      S.cut.is(~Name(), ~Lb.Name.cmp, ~name.trans, Lb.Names.cuts(rest, ks), j, cuts.is(rest, ks, h))

def cuts.at(c: Cmp, b: Bool, -m: Maybe<&2, Name()>) -> {S.At(Name(), c, None{}, But(b, m)) == But(Bool.or(Cmp.is_eq(c), b), m) : Maybe<&2, Name()>}:
  match c:
    case EQ{}:
      {==}
    case LT{}:
      {==}
    case GT{}:
      {==}

def cuts.find(js: Names(), +ks: Names(), +k: Name(), +h: Ord(ks)) -> {Find(Lb.Names.cuts(js, ks), k) == But(Mem(js, k), Find(ks, k)) : Maybe<&2, Name()>}:
  match js:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      Equal.trans(Maybe<&2, Name()>, Find(Lb.Names.cuts(Con{j, rest}, ks), k), S.At(Name(), Lb.Name.cmp(k, j), None{}, Find(Lb.Names.cuts(rest, ks), k)), But(Mem(Con{j, rest}, k), Find(ks, k)),
        S.cut.find(~Name(), ~Lb.Name.cmp, ~name.flip, ~name.trans, ~name.same, Lb.Names.cuts(rest, ks), j, k, cuts.is(rest, ks, h)),
        (%Equal.sym(Maybe<&2, Name()>, Find(Lb.Names.cuts(rest, ks), k), But(Mem(rest, k), Find(ks, k)), cuts.find(rest, ks, k, h)) : {S.At(Name(), Lb.Name.cmp(k, j), None{}, _) == But(Mem(Con{j, rest}, k), Find(ks, k)) : Maybe<&2, Name()>};
         cuts.at(Lb.Name.cmp(k, j), Mem(rest, k), Find(ks, k))))

def cmp.cell(c: Cmp, +k: Name(), +j: Name(), +d: U32, ec: {Lb.Name.cmp(k, j) == c : Cmp}, hj: {Cell(j) == d : U32}, e: {U32.is_eq(d, Cell(k)) == False{} : Bool}) -> {Cmp.is_eq(c) == False{} : Bool}:
  match c:
    case EQ{}:
      K.ft({True{} == False{} : Bool}, (%Np.u32.refl(Cell(k)) : {_ == False{} : Bool};
        (%Equal.trans(U32, d, Cell(j), Cell(k), Equal.sym(U32, Cell(j), d, hj), Equal.cong(Name(), U32, i => Cell(i), j, k, Equal.sym(Name(), k, j, O.name.eq(k, j, ec)))) : {U32.is_eq(_, Cell(k)) == False{} : Bool}; e) : {True{} == False{} : Bool}))
    case LT{}:
      {==}
    case GT{}:
      {==}

# a name with other bits is not there
def mem.cell(us: Uses(), +k: Name(), +d: U32, h: Fit(d, us), +e: {U32.is_eq(d, Cell(k)) == False{} : Bool}) -> {Mem(Lb.Uses.names(us), k) == False{} : Bool}:
  match us:
    case Nil{}:
      {==}
    case Con{Lb.Use{+j, _}, +rest}:
      (hj, hr) = h
      %Equal.sym(Bool, Cmp.is_eq(Lb.Name.cmp(k, j)), False{}, cmp.cell(Lb.Name.cmp(k, j), k, j, d, {==}, hj, e)) : {Bool.or(_, Mem(Lb.Uses.names(rest), k)) == False{} : Bool}
      mem.cell(rest, k, d, hr, e)

def rest.cell(us: Uses(), +k: Name(), +d: U32, h: Fit(d, us), +e: {U32.is_eq(d, Cell(k)) == False{} : Bool}) -> {Mem(Lb.Uses.rest(us), k) == False{} : Bool}:
  match us:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      (_, hr) = h
      mem.cell(rest, k, d, hr, e)

def others.put(ls: Lb.Labels, -c: U32, -us: Uses(), -vs: Uses()) -> {Lb.Labels.others(Lb.Labels.put(c, us, vs, ls)) == Lb.Names.sets(Lb.Uses.rest(vs), Lb.Names.cuts(Lb.Uses.rest(us), Lb.Labels.others(ls))) : Names()}:
  match ls:
    case Lb.Labels{_, _}:
      {==}

# the others after the operation o
def Rest(+o: Op, +ls: Lb.Labels) -> Names():
  +us = Lb.Labels.at(ls, Cell(Op.name(o)))
  Lb.Names.sets(Lb.Uses.rest(New(o, us)), Lb.Names.cuts(Lb.Uses.rest(us), Lb.Labels.others(ls)))

def others.do(+o: Op, +ls: Lb.Labels) -> {Lb.Labels.others(Do(o, ls)) == Rest(o, ls) : Names()}:
  %Equal.sym(Lb.Labels, Do(o, ls), Lb.Labels.put(Cell(Op.name(o)), Lb.Labels.at(ls, Cell(Op.name(o))), New(o, Lb.Labels.at(ls, Cell(Op.name(o)))), ls), do.is(o, ls)) : {Lb.Labels.others(_) == Rest(o, ls) : Names()}
  others.put(ls, Cell(Op.name(o)), Lb.Labels.at(ls, Cell(Op.name(o))), New(o, Lb.Labels.at(ls, Cell(Op.name(o)))))

# FACT: the others are in their order
def others.is(os: Ops()) -> Ord(Lb.Labels.others(Run(os))):
  match os:
    case Nil{}:
      Unit{}
    case Con{+o, +rest}:
      %Equal.sym(Names(), Lb.Labels.others(Do(o, Run(rest))), Rest(o, Run(rest)), others.do(o, Run(rest))) : Ord(_)
      sets.is(Lb.Uses.rest(New(o, Lb.Labels.at(Run(rest), Cell(Op.name(o))))), Lb.Names.cuts(Lb.Uses.rest(Lb.Labels.at(Run(rest), Cell(Op.name(o)))), Lb.Labels.others(Run(rest))),
        cuts.is(Lb.Uses.rest(Lb.Labels.at(Run(rest), Cell(Op.name(o)))), Lb.Labels.others(Run(rest)), others.is(rest)))

# whether k is in use and not the first one with its bits
def Late(+ls: Lb.Labels, +k: Name()) -> Bool:
  Mem(Lb.Uses.rest(Lb.Labels.at(ls, Cell(k))), k)

def but.also(b: Bool, -k: Name()) -> {But(b, Also(b, k, None{})) == None{} : Maybe<&2, Name()>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def late.if(b: Bool, +o: Op, +r: Ops(), +k: Name(), +eb: {Near(o, Cell(k)) == b : Bool}, ih: {Find(Lb.Labels.others(Run(r)), k) == Also(Late(Run(r), k), k, None{}) : Maybe<&2, Name()>}) ->
  {Also(Mem(Lb.Uses.rest(New(o, Lb.Labels.at(Run(r), Cell(Op.name(o))))), k), k, But(Mem(Lb.Uses.rest(Lb.Labels.at(Run(r), Cell(Op.name(o)))), k), Find(Lb.Labels.others(Run(r)), k))) ==
    Also(Mem(Lb.Uses.rest(At(b, o, Lb.Labels.at(Run(r), Cell(k)))), k), k, None{}) : Maybe<&2, Name()>}:
  match b:
    case True{}:
      %Equal.sym(Maybe<&2, Name()>, Find(Lb.Labels.others(Run(r)), k), Also(Late(Run(r), k), k, None{}), ih) :
        {Also(Mem(Lb.Uses.rest(New(o, Lb.Labels.at(Run(r), Cell(Op.name(o))))), k), k, But(Mem(Lb.Uses.rest(Lb.Labels.at(Run(r), Cell(Op.name(o)))), k), _)) == Also(Mem(Lb.Uses.rest(New(o, Lb.Labels.at(Run(r), Cell(k)))), k), k, None{}) : Maybe<&2, Name()>}
      %Equal.sym(U32, Cell(Op.name(o)), Cell(k), u32.is(Cell(Op.name(o)), Cell(k), eb)) :
        {Also(Mem(Lb.Uses.rest(New(o, Lb.Labels.at(Run(r), _))), k), k, But(Mem(Lb.Uses.rest(Lb.Labels.at(Run(r), _)), k), Also(Late(Run(r), k), k, None{}))) == Also(Mem(Lb.Uses.rest(New(o, Lb.Labels.at(Run(r), Cell(k)))), k), k, None{}) : Maybe<&2, Name()>}
      Equal.cong(Maybe<&2, Name()>, Maybe<&2, Name()>, m => Also(Mem(Lb.Uses.rest(New(o, Lb.Labels.at(Run(r), Cell(k)))), k), k, m), But(Late(Run(r), k), Also(Late(Run(r), k), k, None{})), None{}, but.also(Late(Run(r), k), k))
    case False{}:
      +us = Lb.Labels.at(Run(r), Cell(Op.name(o)))
      %Equal.sym(Bool, Mem(Lb.Uses.rest(New(o, us)), k), False{}, rest.cell(New(o, us), k, Cell(Op.name(o)), new.fit(o, us, Cell(Op.name(o)), {==}, at.fit(r, Cell(Op.name(o)))), eb)) :
        {Also(_, k, But(Mem(Lb.Uses.rest(us), k), Find(Lb.Labels.others(Run(r)), k))) == Also(Late(Run(r), k), k, None{}) : Maybe<&2, Name()>}
      %Equal.sym(Bool, Mem(Lb.Uses.rest(us), k), False{}, rest.cell(us, k, Cell(Op.name(o)), at.fit(r, Cell(Op.name(o))), eb)) :
        {But(_, Find(Lb.Labels.others(Run(r)), k)) == Also(Late(Run(r), k), k, None{}) : Maybe<&2, Name()>}
      ih

# FACT: the others are the names in use that are not the first ones with their bits
def others.find(os: Ops(), +k: Name()) -> {Find(Lb.Labels.others(Run(os)), k) == Also(Late(Run(os), k), k, None{}) : Maybe<&2, Name()>}:
  match os:
    case Nil{}:
      {==}
    case Con{+o, +rest}:
      +us = Lb.Labels.at(Run(rest), Cell(Op.name(o)))
      +ks = Lb.Labels.others(Run(rest))
      %Equal.sym(Names(), Lb.Labels.others(Do(o, Run(rest))), Rest(o, Run(rest)), others.do(o, Run(rest))) : {Find(_, k) == Also(Late(Run(Con{o, rest}), k), k, None{}) : Maybe<&2, Name()>}
      %Equal.sym(Uses(), Lb.Labels.at(Do(o, Run(rest)), Cell(k)), At(Near(o, Cell(k)), o, Lb.Labels.at(Run(rest), Cell(k))), at.do(o, Run(rest), Cell(k))) : {Find(Rest(o, Run(rest)), k) == Also(Mem(Lb.Uses.rest(_), k), k, None{}) : Maybe<&2, Name()>}
      %Equal.sym(Maybe<&2, Name()>, Find(Rest(o, Run(rest)), k), Also(Mem(Lb.Uses.rest(New(o, us)), k), k, Find(Lb.Names.cuts(Lb.Uses.rest(us), ks), k)), sets.find(Lb.Uses.rest(New(o, us)), Lb.Names.cuts(Lb.Uses.rest(us), ks), k)) :
        {_ == Also(Mem(Lb.Uses.rest(At(Near(o, Cell(k)), o, Lb.Labels.at(Run(rest), Cell(k)))), k), k, None{}) : Maybe<&2, Name()>}
      %Equal.sym(Maybe<&2, Name()>, Find(Lb.Names.cuts(Lb.Uses.rest(us), ks), k), But(Mem(Lb.Uses.rest(us), k), Find(ks, k)), cuts.find(Lb.Uses.rest(us), ks, k, others.is(rest))) :
        {Also(Mem(Lb.Uses.rest(New(o, us)), k), k, _) == Also(Mem(Lb.Uses.rest(At(Near(o, Cell(k)), o, Lb.Labels.at(Run(rest), Cell(k)))), k), k, None{}) : Maybe<&2, Name()>}
      late.if(Near(o, Cell(k)), o, rest, k, {==}, others.find(rest, k))

# The same uses
# -------------

# one finds each thing of a list in order in it
def lift(~A: Data, ~cmp: A -> A -> Cmp,
  ~flip: @+a: A -> @+b: A -> {cmp(b, a) == Ord1.flip(cmp(a, b)) : Cmp},
  zs: List<&2, A>, +x: A, +rest: List<&2, A>, l: S.All(A, zs, z => {cmp(x, z) == LT{} : Cmp}), h: S.All(A, zs, z => S.Has(~A, ~cmp, rest, z))) -> S.All(A, zs, z => S.Has(~A, ~cmp, Con{x, rest}, z)):
  match zs:
    case Nil{}:
      Unit{}
    case Con{+z, +more}:
      (lz, lr) = l
      (hz, hr) = h
      ((%Equal.sym(Maybe<&2, A>, Lb.Sorted.find(~A, ~cmp, Con{x, rest}, z), Lb.Sorted.find(~A, ~cmp, rest, z), S.after(~A, ~cmp, ~flip, x, rest, z, lz)) : {_ == Some{z} : Maybe<&2, A>}; hz), lift(~A, ~cmp, ~flip, more, x, rest, lr, hr))

def own(~A: Data, ~cmp: A -> A -> Cmp,
  ~flip: @+a: A -> @+b: A -> {cmp(b, a) == Ord1.flip(cmp(a, b)) : Cmp},
  ~trans: @+a: A -> @+b: A -> @+c: A -> {cmp(a, b) == LT{} : Cmp} -> {cmp(b, c) == LT{} : Cmp} -> {cmp(a, c) == LT{} : Cmp},
  ~refl: @+a: A -> {cmp(a, a) == EQ{} : Cmp},
  xs: List<&2, A>, h: S.Is(~A, ~cmp, xs)) -> S.All(A, xs, x => S.Has(~A, ~cmp, xs, x)):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+y, +rest}:
      (+lo, +ir) = h
      ((%Equal.sym(Cmp, cmp(y, y), EQ{}, refl(y)) : {Lb.Sorted.find.if(A, _, y, u => Lb.Sorted.find(~A, ~cmp, rest, y)) == Some{y} : Maybe<&2, A>}; {==}),
        lift(~A, ~cmp, ~flip, rest, y, rest, S.lows(~A, ~cmp, ~trans, rest, y, lo, ir), own(~A, ~cmp, ~flip, ~trans, ~refl, rest, ir)))

def use.refl(+a: Lb.Use) -> {Lb.Use.cmp(a, a) == EQ{} : Cmp}:
  match a:
    case Lb.Use{+k, _}:
      O.name.refl(k)

def name.refl(+a: Name()) -> {Lb.Name.cmp(a, a) == EQ{} : Cmp}:
  O.name.refl(a)

# the names of the operations os
def Of(os: Ops()) -> Names():
  match os:
    case Nil{}:
      Nil{}
    case Con{o, rest}:
      Con{Op.name(o), Of(rest)}

# for the names of a, a and b count the same uses
def Half(+a: Ops(), +b: Ops()) -> Data:
  S.All(Name(), Of(a), k => {Count(a, k) == Count(b, k) : Nat})

# a and b count the same uses
def Agree(+a: Ops(), +b: Ops()) -> Data:
  K.P2(Half(a, b), Half(b, a))

def all.at.if(c: Cmp, +o: Op, +k: Name(), +m: Nat, -n: Nat, -p: Name() -> Data, ec: {Lb.Name.cmp(k, Op.name(o)) == c : Cmp}, e: {Pick(c, After(o, m), m) == 1n+n : Nat}, h: p(Op.name(o)), ih: {m == 1n+n : Nat} -> p(k)) -> p(k):
  match c:
    case EQ{}:
      %Equal.sym(Name(), k, Op.name(o), O.name.eq(k, Op.name(o), ec)) : p(_)
      h
    case LT{}:
      ih(e)
    case GT{}:
      ih(e)

# a name that is in use is the name of an operation
def all.at(os: Ops(), +k: Name(), +n: Nat, -p: Name() -> Data, h: S.All(Name(), Of(os), p), e: {Count(os, k) == 1n+n : Nat}) -> p(k):
  match os:
    case Nil{}:
      K.ft(p(k), Equal.cong(Nat, Bool, m => Nat.is_eq(m, 0n), 0n, 1n+n, e))
    case Con{+o, +rest}:
      (ho, hr) = h
      all.at.if(Lb.Name.cmp(k, Op.name(o)), o, k, Count(rest, k), n, p, {==}, e, ho, q => all.at(rest, k, n, p, hr, q))

def seen.if(n: Nat, +a: Ops(), +b: Ops(), +k: Name(), +x: Lb.Use, g: Half(a, b), +e: {Count(a, k) == n : Nat}, h: {Seen(k, n) == Some{x} : Maybe<&2, Lb.Use>}) -> {Seen(k, Count(b, k)) == Some{x} : Maybe<&2, Lb.Use>}:
  match n:
    case 0n:
      K.none.some(Lb.Use, {Seen(k, Count(b, k)) == Some{x} : Maybe<&2, Lb.Use>}, x, h)
    case 1n++m:
      %Equal.trans(Nat, 1n+m, Count(a, k), Count(b, k), Equal.sym(Nat, Count(a, k), 1n+m, e), all.at(a, k, m, i => {Count(a, i) == Count(b, i) : Nat}, g, e)) : {Seen(k, _) == Some{x} : Maybe<&2, Lb.Use>}
      h

# the count of a use says nothing about where it is
def look.any(us: Uses(), +k: Name(), +n: Nat) -> {Lb.Sorted.find(~Lb.Use, ~Lb.Use.cmp, us, Lb.Use{k, n}) == Look(us, k) : Maybe<&2, Lb.Use>}:
  match us:
    case Nil{}:
      {==}
    case Con{Lb.Use{+j, +m}, +rest}:
      Equal.cong(Maybe<&2, Lb.Use>, Maybe<&2, Lb.Use>, r => Lb.Sorted.find.if(Lb.Use, Lb.Name.cmp(k, j), Lb.Use{j, m}, u => r), Lb.Sorted.find(~Lb.Use, ~Lb.Use.cmp, rest, Lb.Use{k, n}), Look(rest, k), look.any(rest, k, n))

def same.use(+k: Name(), +n: Nat, +a: Ops(), +b: Ops(), +c: U32, g: Half(a, b), +e: {Cell(k) == c : U32}, h: S.Has(~Lb.Use, ~Lb.Use.cmp, Lb.Labels.at(Run(a), c), Lb.Use{k, n})) -> S.Has(~Lb.Use, ~Lb.Use.cmp, Lb.Labels.at(Run(b), c), Lb.Use{k, n}):
  %Equal.sym(Maybe<&2, Lb.Use>, Lb.Sorted.find(~Lb.Use, ~Lb.Use.cmp, Lb.Labels.at(Run(b), c), Lb.Use{k, n}), Look(Lb.Labels.at(Run(b), c), k), look.any(Lb.Labels.at(Run(b), c), k, n)) : {_ == Some{Lb.Use{k, n}} : Maybe<&2, Lb.Use>}
  %e : {Look(Lb.Labels.at(Run(b), _), k) == Some{Lb.Use{k, n}} : Maybe<&2, Lb.Use>}
  %Equal.sym(Maybe<&2, Lb.Use>, Look(Lb.Labels.at(Run(b), Cell(k)), k), Seen(k, Count(b, k)), at.find(b, k)) : {_ == Some{Lb.Use{k, n}} : Maybe<&2, Lb.Use>}
  seen.if(Count(a, k), a, b, k, Lb.Use{k, n}, g, {==},
    (%at.find(a, k) : {_ == Some{Lb.Use{k, n}} : Maybe<&2, Lb.Use>};
     (%look.any(Lb.Labels.at(Run(a), Cell(k)), k, n) : {_ == Some{Lb.Use{k, n}} : Maybe<&2, Lb.Use>};
      (%Equal.sym(U32, Cell(k), c, e) : {Lb.Sorted.find(~Lb.Use, ~Lb.Use.cmp, Lb.Labels.at(Run(a), _), Lb.Use{k, n}) == Some{Lb.Use{k, n}} : Maybe<&2, Lb.Use>}; h))))

def same.at(us: Uses(), +a: Ops(), +b: Ops(), +c: U32, +g: Half(a, b), f: Fit(c, us), h: S.All(Lb.Use, us, x => S.Has(~Lb.Use, ~Lb.Use.cmp, Lb.Labels.at(Run(a), c), x))) -> S.All(Lb.Use, us, x => S.Has(~Lb.Use, ~Lb.Use.cmp, Lb.Labels.at(Run(b), c), x)):
  match us:
    case Nil{}:
      Unit{}
    case Con{Lb.Use{+k, +n}, +rest}:
      (fk, fr) = f
      (hk, hr) = h
      (same.use(k, n, a, b, c, g, fk, hk), same.at(rest, a, b, c, g, fr, hr))

# FACT: when a and b count the same uses, the labels with some bits are the same
def at.same(+a: Ops(), +b: Ops(), +c: U32, g: Agree(a, b)) -> {Lb.Labels.at(Run(a), c) == Lb.Labels.at(Run(b), c) : Uses()}:
  (+g1, +g2) = g
  +x = Lb.Labels.at(Run(a), c)
  +y = Lb.Labels.at(Run(b), c)
  S.ext(~Lb.Use, ~Lb.Use.cmp, ~use.flip, ~use.trans, x, y, at.is(a, c), at.is(b, c),
    same.at(x, a, b, c, g1, at.fit(a, c), own(~Lb.Use, ~Lb.Use.cmp, ~use.flip, ~use.trans, ~use.refl, x, at.is(a, c))),
    same.at(y, b, a, c, g2, at.fit(b, c), own(~Lb.Use, ~Lb.Use.cmp, ~use.flip, ~use.trans, ~use.refl, y, at.is(b, c))))

def same.others(js: Names(), +a: Ops(), +b: Ops(), +g: Agree(a, b), h: S.All(Name(), js, k => S.Has(~Name(), ~Lb.Name.cmp, Lb.Labels.others(Run(a)), k))) -> S.All(Name(), js, k => S.Has(~Name(), ~Lb.Name.cmp, Lb.Labels.others(Run(b)), k)):
  match js:
    case Nil{}:
      Unit{}
    case Con{+k, +rest}:
      (hk, hr) = h
      ((%Equal.sym(Maybe<&2, Name()>, Find(Lb.Labels.others(Run(b)), k), Also(Late(Run(b), k), k, None{}), others.find(b, k)) : {_ == Some{k} : Maybe<&2, Name()>};
        (%at.same(a, b, Cell(k), g) : {Also(Mem(Lb.Uses.rest(_), k), k, None{}) == Some{k} : Maybe<&2, Name()>};
         (%others.find(a, k) : {_ == Some{k} : Maybe<&2, Name()>}; hk))),
       same.others(rest, a, b, g, hr))

# FACT: and the others are the same
def others.same(+a: Ops(), +b: Ops(), +g: Agree(a, b)) -> {Lb.Labels.others(Run(a)) == Lb.Labels.others(Run(b)) : Names()}:
  (+g1, +g2) = g
  +x = Lb.Labels.others(Run(a))
  +y = Lb.Labels.others(Run(b))
  S.ext(~Name(), ~Lb.Name.cmp, ~name.flip, ~name.trans, x, y, others.is(a), others.is(b),
    same.others(x, a, b, (g1, g2), own(~Name(), ~Lb.Name.cmp, ~name.flip, ~name.trans, ~name.refl, x, others.is(a))),
    same.others(y, b, a, (g2, g1), own(~Name(), ~Lb.Name.cmp, ~name.flip, ~name.trans, ~name.refl, y, others.is(b))))

# Tables as operations
# --------------------

# one object more has the names of t, then r
def More(-V: Data, t: Nm.Trie<V>, r: Ops()) -> Ops():
  match t:
    case Nm.Trie.empty{}:
      r
    case Nm.Trie.node{_, k, _, lo, hi}:
      More(V, hi, More(V, lo, Con{Op.more{k}, r}))

# one object less has them
def Fewer(-V: Data, t: Nm.Trie<V>, r: Ops()) -> Ops():
  match t:
    case Nm.Trie.empty{}:
      r
    case Nm.Trie.node{_, k, _, lo, hi}:
      Fewer(V, hi, Fewer(V, lo, Con{Op.less{k}, r}))

def run.more(-V: Data, t: Nm.Trie<V>, +r: Ops()) -> {Run(More(V, t, r)) == Lb.Labels.more(V, t, Run(r)) : Lb.Labels}:
  match t:
    case Nm.Trie.empty{}:
      {==}
    case Nm.Trie.node{_, +k, _, +lo, +hi}:
      Equal.trans(Lb.Labels, Run(More(V, hi, More(V, lo, Con{Op.more{k}, r}))), Lb.Labels.more(V, hi, Run(More(V, lo, Con{Op.more{k}, r}))), Lb.Labels.more(V, hi, Lb.Labels.more(V, lo, Run(Con{Op.more{k}, r}))),
        run.more(V, hi, More(V, lo, Con{Op.more{k}, r})), Equal.cong(Lb.Labels, Lb.Labels, l => Lb.Labels.more(V, hi, l), Run(More(V, lo, Con{Op.more{k}, r})), Lb.Labels.more(V, lo, Run(Con{Op.more{k}, r})), run.more(V, lo, Con{Op.more{k}, r})))

def run.less(-V: Data, t: Nm.Trie<V>, +r: Ops()) -> {Run(Fewer(V, t, r)) == Lb.Labels.less(V, t, Run(r)) : Lb.Labels}:
  match t:
    case Nm.Trie.empty{}:
      {==}
    case Nm.Trie.node{_, +k, _, +lo, +hi}:
      Equal.trans(Lb.Labels, Run(Fewer(V, hi, Fewer(V, lo, Con{Op.less{k}, r}))), Lb.Labels.less(V, hi, Run(Fewer(V, lo, Con{Op.less{k}, r}))), Lb.Labels.less(V, hi, Lb.Labels.less(V, lo, Run(Con{Op.less{k}, r}))),
        run.less(V, hi, Fewer(V, lo, Con{Op.less{k}, r})), Equal.cong(Lb.Labels, Lb.Labels, l => Lb.Labels.less(V, hi, l), Run(Fewer(V, lo, Con{Op.less{k}, r})), Lb.Labels.less(V, lo, Run(Con{Op.less{k}, r})), run.less(V, lo, Con{Op.less{k}, r})))

# how many nodes of t have the name k
def Nodes(-V: Data, t: Nm.Trie<V>, +k: Name()) -> Nat:
  match t:
    case Nm.Trie.empty{}:
      0n
    case Nm.Trie.node{_, j, _, lo, hi}:
      Nat.add(Nodes(V, hi, k), Nat.add(Nodes(V, lo, k), Pick(Lb.Name.cmp(k, j), 1n, 0n)))

def pick.more(c: Cmp, -n: Nat) -> {Pick(c, 1n+n, n) == Nat.add(Pick(c, 1n, 0n), n) : Nat}:
  match c:
    case EQ{}:
      {==}
    case LT{}:
      {==}
    case GT{}:
      {==}

# FACT: how many objects use k after one more has the names of t
def count.more(-V: Data, t: Nm.Trie<V>, +r: Ops(), +k: Name()) -> {Count(More(V, t, r), k) == Nat.add(Nodes(V, t, k), Count(r, k)) : Nat}:
  match t:
    case Nm.Trie.empty{}:
      {==}
    case Nm.Trie.node{_, +j, _, +lo, +hi}:
      +p = Pick(Lb.Name.cmp(k, j), 1n, 0n)
      +n = Count(r, k)
      %Equal.sym(Nat, Count(More(V, hi, More(V, lo, Con{Op.more{j}, r})), k), Nat.add(Nodes(V, hi, k), Count(More(V, lo, Con{Op.more{j}, r}), k)), count.more(V, hi, More(V, lo, Con{Op.more{j}, r}), k)) :
        {_ == Nat.add(Nat.add(Nodes(V, hi, k), Nat.add(Nodes(V, lo, k), p)), n) : Nat}
      %Equal.sym(Nat, Count(More(V, lo, Con{Op.more{j}, r}), k), Nat.add(Nodes(V, lo, k), Count(Con{Op.more{j}, r}, k)), count.more(V, lo, Con{Op.more{j}, r}, k)) :
        {Nat.add(Nodes(V, hi, k), _) == Nat.add(Nat.add(Nodes(V, hi, k), Nat.add(Nodes(V, lo, k), p)), n) : Nat}
      %Equal.sym(Nat, Pick(Lb.Name.cmp(k, j), 1n+n, n), Nat.add(p, n), pick.more(Lb.Name.cmp(k, j), n)) : {Nat.add(Nodes(V, hi, k), Nat.add(Nodes(V, lo, k), _)) == Nat.add(Nat.add(Nodes(V, hi, k), Nat.add(Nodes(V, lo, k), p)), n) : Nat}
      %Equal.sym(Nat, Nat.add(Nat.add(Nodes(V, hi, k), Nat.add(Nodes(V, lo, k), p)), n), Nat.add(Nodes(V, hi, k), Nat.add(Nat.add(Nodes(V, lo, k), p), n)), K.add.assoc(Nodes(V, hi, k), Nat.add(Nodes(V, lo, k), p), n)) :
        {Nat.add(Nodes(V, hi, k), Nat.add(Nodes(V, lo, k), Nat.add(p, n))) == _ : Nat}
      Equal.cong(Nat, Nat, m => Nat.add(Nodes(V, hi, k), m), Nat.add(Nodes(V, lo, k), Nat.add(p, n)), Nat.add(Nat.add(Nodes(V, lo, k), p), n), Equal.sym(Nat, Nat.add(Nat.add(Nodes(V, lo, k), p), n), Nat.add(Nodes(V, lo, k), Nat.add(p, n)), K.add.assoc(Nodes(V, lo, k), p, n)))

def zero.sub(c: Nat) -> {Nat.sub(0n, c) == 0n : Nat}:
  match c:
    case 0n:
      {==}
    case 1n+_:
      {==}

def sub.two(a: Nat, b: Nat, +c: Nat) -> {Nat.sub(Nat.sub(a, b), c) == Nat.sub(a, Nat.add(b, c)) : Nat}:
  match a b:
    case +n 0n:
      %Equal.sym(Nat, Nat.sub(n, 0n), n, K.sub.zero(n)) : {Nat.sub(_, c) == Nat.sub(n, c) : Nat}
      {==}
    case 0n 1n+_:
      zero.sub(c)
    case 1n+p 1n+q:
      sub.two(p, q, c)

def pick.less(c: Cmp, n: Nat) -> {Pick(c, Less(n), n) == Nat.sub(n, Pick(c, 1n, 0n)) : Nat}:
  match c n:
    case EQ{} 0n:
      {==}
    case EQ{} 1n++m:
      Equal.sym(Nat, Nat.sub(m, 0n), m, K.sub.zero(m))
    case LT{} +m:
      Equal.sym(Nat, Nat.sub(m, 0n), m, K.sub.zero(m))
    case GT{} +m:
      Equal.sym(Nat, Nat.sub(m, 0n), m, K.sub.zero(m))

# FACT: and after one less has them
def count.less(-V: Data, t: Nm.Trie<V>, +r: Ops(), +k: Name()) -> {Count(Fewer(V, t, r), k) == Nat.sub(Count(r, k), Nodes(V, t, k)) : Nat}:
  match t:
    case Nm.Trie.empty{}:
      Equal.sym(Nat, Nat.sub(Count(r, k), 0n), Count(r, k), K.sub.zero(Count(r, k)))
    case Nm.Trie.node{_, +j, _, +lo, +hi}:
      +p = Pick(Lb.Name.cmp(k, j), 1n, 0n)
      +n = Count(r, k)
      %Equal.sym(Nat, Count(Fewer(V, hi, Fewer(V, lo, Con{Op.less{j}, r})), k), Nat.sub(Count(Fewer(V, lo, Con{Op.less{j}, r}), k), Nodes(V, hi, k)), count.less(V, hi, Fewer(V, lo, Con{Op.less{j}, r}), k)) :
        {_ == Nat.sub(n, Nat.add(Nodes(V, hi, k), Nat.add(Nodes(V, lo, k), p))) : Nat}
      %Equal.sym(Nat, Count(Fewer(V, lo, Con{Op.less{j}, r}), k), Nat.sub(Count(Con{Op.less{j}, r}, k), Nodes(V, lo, k)), count.less(V, lo, Con{Op.less{j}, r}, k)) :
        {Nat.sub(_, Nodes(V, hi, k)) == Nat.sub(n, Nat.add(Nodes(V, hi, k), Nat.add(Nodes(V, lo, k), p))) : Nat}
      %Equal.sym(Nat, Pick(Lb.Name.cmp(k, j), Less(n), n), Nat.sub(n, p), pick.less(Lb.Name.cmp(k, j), n)) : {Nat.sub(Nat.sub(_, Nodes(V, lo, k)), Nodes(V, hi, k)) == Nat.sub(n, Nat.add(Nodes(V, hi, k), Nat.add(Nodes(V, lo, k), p))) : Nat}
      %Equal.sym(Nat, Nat.sub(Nat.sub(n, p), Nodes(V, lo, k)), Nat.sub(n, Nat.add(p, Nodes(V, lo, k))), sub.two(n, p, Nodes(V, lo, k))) : {Nat.sub(_, Nodes(V, hi, k)) == Nat.sub(n, Nat.add(Nodes(V, hi, k), Nat.add(Nodes(V, lo, k), p))) : Nat}
      %Equal.sym(Nat, Nat.sub(Nat.sub(n, Nat.add(p, Nodes(V, lo, k))), Nodes(V, hi, k)), Nat.sub(n, Nat.add(Nat.add(p, Nodes(V, lo, k)), Nodes(V, hi, k))), sub.two(n, Nat.add(p, Nodes(V, lo, k)), Nodes(V, hi, k))) :
        {_ == Nat.sub(n, Nat.add(Nodes(V, hi, k), Nat.add(Nodes(V, lo, k), p))) : Nat}
      %K.add.comm(p, Nodes(V, lo, k)) : {Nat.sub(n, Nat.add(Nat.add(p, Nodes(V, lo, k)), Nodes(V, hi, k))) == Nat.sub(n, Nat.add(Nodes(V, hi, k), _)) : Nat}
      %K.add.comm(Nat.add(p, Nodes(V, lo, k)), Nodes(V, hi, k)) : {Nat.sub(n, Nat.add(Nat.add(p, Nodes(V, lo, k)), Nodes(V, hi, k))) == Nat.sub(n, _) : Nat}
      {==}
