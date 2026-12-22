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
import ../../Names/impl.bend as Nm
import ../../Names/proof.bend as Np
import ../../Object/impl.bend as Ob
import ../../shared/wasm/kit.bend as K
import ../impl.bend as Lk
import ./num_order.bend as O
import ./num_sorted.bend as S
import ./num_edit.bend as E

def Name() -> Data:
  List<&2, Word(8n)>

def Names() -> Data:
  List<&2, Name()>

def Uses() -> Data:
  List<&2, Lk.Use>

# Tries by numbers
# ----------------

def same.hash(b: Bool, -j: Name(), -k: Name(), h: {Nm.Same.if(b, j, k) == True{} : Bool}) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      h

def u32.is(+a: U32, +b: U32, h: {U32.is_eq(a, b) == True{} : Bool}) -> {a == b : U32}:
  O.u32.eq(a, b, E.is.eq(U32.cmp(a, b), h))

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

def at.near(ls: Lk.Labels, +c: U32, -us: Uses(), +vs: Uses()) -> {Lk.Labels.at(Lk.Labels.put(c, us, vs, ls), c) == vs : Uses()}:
  match ls:
    case Lk.Labels{+cs, _}:
      Equal.cong(Maybe<&2, Uses()>, Uses(), m => Maybe.default(&2, Uses(), m, Nil{}), Nm.Trie.find(Uses(), Nm.Trie.put(Uses(), cs, c, c, Nil{}, Some{vs}), c, c, Nil{}), Some{vs}, Np.find.same(Uses(), cs, c, c, Nil{}, Some{vs}))

def at.far(ls: Lk.Labels, +c: U32, -us: Uses(), +vs: Uses(), +d: U32, h: {U32.is_eq(c, d) == False{} : Bool}) -> {Lk.Labels.at(Lk.Labels.put(c, us, vs, ls), d) == Lk.Labels.at(ls, d) : Uses()}:
  match ls:
    case Lk.Labels{+cs, _}:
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
  Lk.Label.cell(Nm.Name.hash(k))

def Do(o: Op, +ls: Lk.Labels) -> Lk.Labels:
  match o:
    case Op.more{+k}:
      Lk.Label.more(Cell(k), k, ls)
    case Op.less{+k}:
      Lk.Label.less(Cell(k), k, ls)

# the labels after the operations os, the last of which comes first
def Run(os: Ops()) -> Lk.Labels:
  match os:
    case Nil{}:
      Lk.Labels.none()
    case Con{o, rest}:
      Do(o, Run(rest))

# what the uses with the bits of o are after it
def New(o: Op, +us: Uses()) -> Uses():
  match o:
    case Op.more{k}:
      Lk.Uses.more(us, k)
    case Op.less{k}:
      Lk.Uses.less(us, k)

def do.is(o: Op, +ls: Lk.Labels) -> {Do(o, ls) == Lk.Labels.put(Cell(Op.name(o)), Lk.Labels.at(ls, Cell(Op.name(o))), New(o, Lk.Labels.at(ls, Cell(Op.name(o)))), ls) : Lk.Labels}:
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

def at.if(b: Bool, +o: Op, +ls: Lk.Labels, +c: U32, +e: {U32.is_eq(Cell(Op.name(o)), c) == b : Bool}) -> {Lk.Labels.at(Do(o, ls), c) == At(b, o, Lk.Labels.at(ls, c)) : Uses()}:
  match b:
    case True{}:
      %u32.is(Cell(Op.name(o)), c, e) : {Lk.Labels.at(Do(o, ls), _) == New(o, Lk.Labels.at(ls, _)) : Uses()}
      %Equal.sym(Lk.Labels, Do(o, ls), Lk.Labels.put(Cell(Op.name(o)), Lk.Labels.at(ls, Cell(Op.name(o))), New(o, Lk.Labels.at(ls, Cell(Op.name(o)))), ls), do.is(o, ls)) :
        {Lk.Labels.at(_, Cell(Op.name(o))) == New(o, Lk.Labels.at(ls, Cell(Op.name(o)))) : Uses()}
      at.near(ls, Cell(Op.name(o)), Lk.Labels.at(ls, Cell(Op.name(o))), New(o, Lk.Labels.at(ls, Cell(Op.name(o)))))
    case False{}:
      %Equal.sym(Lk.Labels, Do(o, ls), Lk.Labels.put(Cell(Op.name(o)), Lk.Labels.at(ls, Cell(Op.name(o))), New(o, Lk.Labels.at(ls, Cell(Op.name(o)))), ls), do.is(o, ls)) :
        {Lk.Labels.at(_, c) == Lk.Labels.at(ls, c) : Uses()}
      at.far(ls, Cell(Op.name(o)), Lk.Labels.at(ls, Cell(Op.name(o))), New(o, Lk.Labels.at(ls, Cell(Op.name(o)))), c, e)

def Near(o: Op, c: U32) -> Bool:
  U32.is_eq(Cell(Op.name(o)), c)

# FACT: the uses with the bits c after the operation o
def at.do(+o: Op, +ls: Lk.Labels, +c: U32) -> {Lk.Labels.at(Do(o, ls), c) == At(Near(o, c), o, Lk.Labels.at(ls, c)) : Uses()}:
  at.if(Near(o, c), o, ls, c, {==})

# Lists with one thing more or less
# ---------------------------------

def set.all.if(-A: Data, c: Cmp, +x: A, +y: A, +rest: List<&2, A>, -s: List<&2, A>, -p: A -> Data, hx: p(x), hy: p(y), hr: S.All(A, rest, p), hs: S.All(A, s, p)) -> S.All(A, Lk.Sorted.set.if(A, c, x, y, rest, u => s), p):
  match c:
    case LT{}:
      (hx, (hy, hr))
    case EQ{}:
      (hx, hr)
    case GT{}:
      (hy, hs)

# what holds of x and of all of xs holds of all of xs with x
def set.all(~A: Data, ~cmp: A -> A -> Cmp, xs: List<&2, A>, +x: A, -p: A -> Data, +hx: p(x), h: S.All(A, xs, p)) -> S.All(A, Lk.Sorted.set(~A, ~cmp, xs, x), p):
  match xs:
    case Nil{}:
      (hx, Unit{})
    case Con{+y, +rest}:
      (hy, +hr) = h
      set.all.if(A, cmp(x, y), x, y, rest, Lk.Sorted.set(~A, ~cmp, rest, x), p, hx, hy, hr, set.all(~A, ~cmp, rest, x, p, hx, hr))

def cut.all.if(-A: Data, c: Cmp, +y: A, +rest: List<&2, A>, -s: List<&2, A>, -p: A -> Data, hy: p(y), hr: S.All(A, rest, p), hs: S.All(A, s, p)) -> S.All(A, Lk.Sorted.cut.if(A, c, y, rest, u => s), p):
  match c:
    case LT{}:
      (hy, hr)
    case EQ{}:
      hr
    case GT{}:
      (hy, hs)

def cut.all(~A: Data, ~cmp: A -> A -> Cmp, xs: List<&2, A>, +x: A, -p: A -> Data, h: S.All(A, xs, p)) -> S.All(A, Lk.Sorted.cut(~A, ~cmp, xs, x), p):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+y, +rest}:
      (hy, +hr) = h
      cut.all.if(A, cmp(x, y), y, rest, Lk.Sorted.cut(~A, ~cmp, rest, x), p, hy, hr, cut.all(~A, ~cmp, rest, x, p, hr))

# Uses in their order
# -------------------

def Use.name(u: Lk.Use) -> Name():
  match u:
    case Lk.Use{k, _}:
      k

def use.cmp(a: Lk.Use, b: Lk.Use) -> {Lk.Use.cmp(a, b) == Lk.Name.cmp(Use.name(a), Use.name(b)) : Cmp}:
  match a b:
    case Lk.Use{_, _} Lk.Use{_, _}:
      {==}

def use.flip(+a: Lk.Use, +b: Lk.Use) -> {Lk.Use.cmp(b, a) == O.flip(Lk.Use.cmp(a, b)) : Cmp}:
  match a b:
    case Lk.Use{+j, _} Lk.Use{+k, _}:
      O.name.flip(j, k)

def use.trans(+a: Lk.Use, +b: Lk.Use, +c: Lk.Use, h: {Lk.Use.cmp(a, b) == LT{} : Cmp}, g: {Lk.Use.cmp(b, c) == LT{} : Cmp}) -> {Lk.Use.cmp(a, c) == LT{} : Cmp}:
  match a b c:
    case Lk.Use{+i, _} Lk.Use{+j, _} Lk.Use{+k, _}:
      O.name.trans(i, j, k, h, g)

def use.same(+a: Lk.Use, +b: Lk.Use, +c: Lk.Use, h: {Lk.Use.cmp(a, b) == EQ{} : Cmp}) -> {Lk.Use.cmp(c, a) == Lk.Use.cmp(c, b) : Cmp}:
  match a b c:
    case Lk.Use{+j, _} Lk.Use{+k, _} Lk.Use{+i, _}:
      Equal.sym(Cmp, Lk.Name.cmp(i, k), Lk.Name.cmp(i, j), O.name.same.r(j, k, i, h))

def name.same(+a: Name(), +b: Name(), +c: Name(), h: {Lk.Name.cmp(a, b) == EQ{} : Cmp}) -> {Lk.Name.cmp(c, a) == Lk.Name.cmp(c, b) : Cmp}:
  Equal.sym(Cmp, Lk.Name.cmp(c, b), Lk.Name.cmp(c, a), O.name.same.r(a, b, c, h))

def name.flip(+a: Name(), +b: Name()) -> {Lk.Name.cmp(b, a) == O.flip(Lk.Name.cmp(a, b)) : Cmp}:
  O.name.flip(a, b)

def name.trans(+a: Name(), +b: Name(), +c: Name(), h: {Lk.Name.cmp(a, b) == LT{} : Cmp}, g: {Lk.Name.cmp(b, c) == LT{} : Cmp}) -> {Lk.Name.cmp(a, c) == LT{} : Cmp}:
  O.name.trans(a, b, c, h, g)

# whether the uses us are in their order
def Is(us: Uses()) -> Data:
  S.Is(~Lk.Use, ~Lk.Use.cmp, us)

# the use of k by n objects takes the place of the one before
def Put(+us: Uses(), +k: Name(), n: Nat) -> Uses():
  match n:
    case 0n:
      Lk.Sorted.cut(~Lk.Use, ~Lk.Use.cmp, us, Lk.Use{k, 0n})
    case 1n++p:
      Lk.Sorted.set(~Lk.Use, ~Lk.Use.cmp, us, Lk.Use{k, 1n+p})

# the use of k by n objects
def Seen(k: Name(), n: Nat) -> Maybe<&2, Lk.Use>:
  match n:
    case 0n:
      None{}
    case 1n+p:
      Some{Lk.Use{k, 1n+p}}

def Look(us: Uses(), +k: Name()) -> Maybe<&2, Lk.Use>:
  Lk.Sorted.find(~Lk.Use, ~Lk.Use.cmp, us, Lk.Use{k, 0n})

def put.is(+us: Uses(), +k: Name(), n: Nat, h: Is(us)) -> Is(Put(us, k, n)):
  match n:
    case 0n:
      S.cut.is(~Lk.Use, ~Lk.Use.cmp, ~use.trans, us, Lk.Use{k, 0n}, h)
    case 1n++p:
      S.set.is(~Lk.Use, ~Lk.Use.cmp, ~use.flip, ~use.same, us, Lk.Use{k, 1n+p}, h)

def put.look(+us: Uses(), +j: Name(), n: Nat, +k: Name(), h: Is(us)) -> {Look(Put(us, j, n), k) == S.At(Lk.Use, Lk.Name.cmp(k, j), Seen(j, n), Look(us, k)) : Maybe<&2, Lk.Use>}:
  match n:
    case 0n:
      S.cut.find(~Lk.Use, ~Lk.Use.cmp, ~use.flip, ~use.trans, ~use.same, us, Lk.Use{j, 0n}, Lk.Use{k, 0n}, h)
    case 1n++p:
      S.set.find(~Lk.Use, ~Lk.Use.cmp, ~use.flip, ~use.trans, ~use.same, us, Lk.Use{j, 1n+p}, Lk.Use{k, 0n})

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
      Pick(Lk.Name.cmp(k, Op.name(o)), After(o, n), n)

def more.if(n: Nat, +us: Uses(), +k: Name(), e: {Look(us, k) == Seen(k, n) : Maybe<&2, Lk.Use>}) -> {Lk.Uses.more(us, k) == Put(us, k, 1n+n) : Uses()}:
  match n:
    case 0n:
      %Equal.sym(Maybe<&2, Lk.Use>, Look(us, k), None{}, e) : {Lk.Sorted.set(~Lk.Use, ~Lk.Use.cmp, us, Lk.Use.more(_, k)) == Put(us, k, 1n) : Uses()}
      {==}
    case 1n++p:
      %Equal.sym(Maybe<&2, Lk.Use>, Look(us, k), Some{Lk.Use{k, 1n+p}}, e) : {Lk.Sorted.set(~Lk.Use, ~Lk.Use.cmp, us, Lk.Use.more(_, k)) == Put(us, k, 1n+(1n+p)) : Uses()}
      {==}

def less.if(n: Nat, +us: Uses(), +k: Name(), e: {Look(us, k) == Seen(k, n) : Maybe<&2, Lk.Use>}) -> {Lk.Uses.less(us, k) == Put(us, k, Less(n)) : Uses()}:
  match n:
    case 0n:
      %Equal.sym(Maybe<&2, Lk.Use>, Look(us, k), None{}, e) : {Lk.Uses.less.if(_, us, k) == Put(us, k, 0n) : Uses()}
      {==}
    case 1n+0n:
      %Equal.sym(Maybe<&2, Lk.Use>, Look(us, k), Some{Lk.Use{k, 1n}}, e) : {Lk.Uses.less.if(_, us, k) == Put(us, k, 0n) : Uses()}
      {==}
    case 1n+(1n++p):
      %Equal.sym(Maybe<&2, Lk.Use>, Look(us, k), Some{Lk.Use{k, 1n+(1n+p)}}, e) : {Lk.Uses.less.if(_, us, k) == Put(us, k, 1n+p) : Uses()}
      {==}

# what an operation does, when n objects used the name before
def new.is(o: Op, +n: Nat, +us: Uses(), e: {Look(us, Op.name(o)) == Seen(Op.name(o), n) : Maybe<&2, Lk.Use>}) -> {New(o, us) == Put(us, Op.name(o), After(o, n)) : Uses()}:
  match o:
    case Op.more{+k}:
      more.if(n, us, k, e)
    case Op.less{+k}:
      less.if(n, us, k, e)

# What there is after some operations
# -----------------------------------

def less.is.if(m: Maybe<&2, Lk.Use>, +us: Uses(), +k: Name(), h: Is(us)) -> Is(Lk.Uses.less.if(m, us, k)):
  match m:
    case None{}:
      S.cut.is(~Lk.Use, ~Lk.Use.cmp, ~use.trans, us, Lk.Use{k, 0n}, h)
    case Some{Lk.Use{_, 0n}}:
      S.cut.is(~Lk.Use, ~Lk.Use.cmp, ~use.trans, us, Lk.Use{k, 0n}, h)
    case Some{Lk.Use{_, 1n+0n}}:
      S.cut.is(~Lk.Use, ~Lk.Use.cmp, ~use.trans, us, Lk.Use{k, 0n}, h)
    case Some{Lk.Use{_, 1n+(1n++p)}}:
      S.set.is(~Lk.Use, ~Lk.Use.cmp, ~use.flip, ~use.same, us, Lk.Use{k, 1n+p}, h)

def new.order(o: Op, +us: Uses(), h: Is(us)) -> Is(New(o, us)):
  match o:
    case Op.more{+k}:
      S.set.is(~Lk.Use, ~Lk.Use.cmp, ~use.flip, ~use.same, us, Lk.Use.more(Look(us, k), k), h)
    case Op.less{+k}:
      less.is.if(Look(us, k), us, k, h)

def order.if(b: Bool, +o: Op, +us: Uses(), h: Is(us)) -> Is(At(b, o, us)):
  match b:
    case True{}:
      new.order(o, us, h)
    case False{}:
      h

# FACT: the uses with the bits c are in their order
def at.is(os: Ops(), +c: U32) -> Is(Lk.Labels.at(Run(os), c)):
  match os:
    case Nil{}:
      Unit{}
    case Con{+o, +rest}:
      %Equal.sym(Uses(), Lk.Labels.at(Do(o, Run(rest)), c), At(Near(o, c), o, Lk.Labels.at(Run(rest), c)), at.do(o, Run(rest), c)) : Is(_)
      order.if(Near(o, c), o, Lk.Labels.at(Run(rest), c), at.is(rest, c))

# the name of the use u has the bits c
def Has(c: U32, u: Lk.Use) -> Data:
  {Cell(Use.name(u)) == c : U32}

def Fit(+c: U32, us: Uses()) -> Data:
  S.All(Lk.Use, us, u => Has(c, u))

def more.name(m: Maybe<&2, Lk.Use>, -k: Name()) -> {Use.name(Lk.Use.more(m, k)) == k : Name()}:
  match m:
    case Some{Lk.Use{_, _}}:
      {==}
    case None{}:
      {==}

def less.fit(m: Maybe<&2, Lk.Use>, +us: Uses(), +k: Name(), +c: U32, e: {Cell(k) == c : U32}, h: Fit(c, us)) -> Fit(c, Lk.Uses.less.if(m, us, k)):
  match m:
    case None{}:
      cut.all(~Lk.Use, ~Lk.Use.cmp, us, Lk.Use{k, 0n}, u => Has(c, u), h)
    case Some{Lk.Use{_, 0n}}:
      cut.all(~Lk.Use, ~Lk.Use.cmp, us, Lk.Use{k, 0n}, u => Has(c, u), h)
    case Some{Lk.Use{_, 1n+0n}}:
      cut.all(~Lk.Use, ~Lk.Use.cmp, us, Lk.Use{k, 0n}, u => Has(c, u), h)
    case Some{Lk.Use{_, 1n+(1n++p)}}:
      set.all(~Lk.Use, ~Lk.Use.cmp, us, Lk.Use{k, 1n+p}, u => Has(c, u), e, h)

def new.fit(o: Op, +us: Uses(), +c: U32, e: {Cell(Op.name(o)) == c : U32}, h: Fit(c, us)) -> Fit(c, New(o, us)):
  match o:
    case Op.more{+k}:
      set.all(~Lk.Use, ~Lk.Use.cmp, us, Lk.Use.more(Look(us, k), k), u => Has(c, u), (%Equal.sym(Name(), Use.name(Lk.Use.more(Look(us, k), k)), k, more.name(Look(us, k), k)) : {Cell(_) == c : U32}; e), h)
    case Op.less{+k}:
      less.fit(Look(us, k), us, k, c, e, h)

def fit.if(b: Bool, +o: Op, +us: Uses(), +c: U32, e: {Near(o, c) == b : Bool}, h: Fit(c, us)) -> Fit(c, At(b, o, us)):
  match b:
    case True{}:
      new.fit(o, us, c, u32.is(Cell(Op.name(o)), c, e), h)
    case False{}:
      h

# FACT: all of them have the bits c
def at.fit(os: Ops(), +c: U32) -> Fit(c, Lk.Labels.at(Run(os), c)):
  match os:
    case Nil{}:
      Unit{}
    case Con{+o, +rest}:
      %Equal.sym(Uses(), Lk.Labels.at(Do(o, Run(rest)), c), At(Near(o, c), o, Lk.Labels.at(Run(rest), c)), at.do(o, Run(rest), c)) : Fit(c, _)
      fit.if(Near(o, c), o, Lk.Labels.at(Run(rest), c), c, {==}, at.fit(rest, c))

def pick.near(c: Cmp, +o: Op, +r: Ops(), +k: Name(), ec: {Lk.Name.cmp(k, Op.name(o)) == c : Cmp}) ->
  {S.At(Lk.Use, c, Seen(Op.name(o), After(o, Count(r, Op.name(o)))), Seen(k, Count(r, k))) == Seen(k, Pick(c, After(o, Count(r, k)), Count(r, k))) : Maybe<&2, Lk.Use>}:
  match c:
    case EQ{}:
      %O.name.eq(k, Op.name(o), ec) : {Seen(_, After(o, Count(r, _))) == Seen(k, After(o, Count(r, k))) : Maybe<&2, Lk.Use>}
      {==}
    case LT{}:
      {==}
    case GT{}:
      {==}

def pick.far(c: Cmp, +o: Op, +r: Ops(), +k: Name(), ec: {Lk.Name.cmp(k, Op.name(o)) == c : Cmp}, h: {Near(o, Cell(k)) == False{} : Bool}) ->
  {Seen(k, Count(r, k)) == Seen(k, Pick(c, After(o, Count(r, k)), Count(r, k))) : Maybe<&2, Lk.Use>}:
  match c:
    case EQ{}:
      K.ft({Seen(k, Count(r, k)) == Seen(k, After(o, Count(r, k))) : Maybe<&2, Lk.Use>},
        (%Np.u32.refl(Cell(k)) : {_ == False{} : Bool}; (%Equal.sym(Name(), k, Op.name(o), O.name.eq(k, Op.name(o), ec)) : {U32.is_eq(Cell(_), Cell(k)) == False{} : Bool}; h) : {True{} == False{} : Bool}))
    case LT{}:
      {==}
    case GT{}:
      {==}

def find.if(b: Bool, +o: Op, +r: Ops(), +k: Name(), +eb: {Near(o, Cell(k)) == b : Bool},
  e: {Look(Lk.Labels.at(Run(r), Cell(Op.name(o))), Op.name(o)) == Seen(Op.name(o), Count(r, Op.name(o))) : Maybe<&2, Lk.Use>}, g: {Look(Lk.Labels.at(Run(r), Cell(k)), k) == Seen(k, Count(r, k)) : Maybe<&2, Lk.Use>}) ->
  {Look(At(b, o, Lk.Labels.at(Run(r), Cell(k))), k) == Seen(k, Pick(Lk.Name.cmp(k, Op.name(o)), After(o, Count(r, k)), Count(r, k))) : Maybe<&2, Lk.Use>}:
  match b:
    case True{}:
      +us = Lk.Labels.at(Run(r), Cell(k))
      +j = Op.name(o)
      +v = After(o, Count(r, j))
      %Equal.sym(Uses(), New(o, us), Put(us, j, v), new.is(o, Count(r, j), us, (%u32.is(Cell(j), Cell(k), eb) : {Look(Lk.Labels.at(Run(r), _), j) == Seen(j, Count(r, j)) : Maybe<&2, Lk.Use>}; e))) :
        {Look(_, k) == Seen(k, Pick(Lk.Name.cmp(k, j), After(o, Count(r, k)), Count(r, k))) : Maybe<&2, Lk.Use>}
      %Equal.sym(Maybe<&2, Lk.Use>, Look(Put(us, j, v), k), S.At(Lk.Use, Lk.Name.cmp(k, j), Seen(j, v), Look(us, k)), put.look(us, j, v, k, at.is(r, Cell(k)))) :
        {_ == Seen(k, Pick(Lk.Name.cmp(k, j), After(o, Count(r, k)), Count(r, k))) : Maybe<&2, Lk.Use>}
      %Equal.sym(Maybe<&2, Lk.Use>, Look(us, k), Seen(k, Count(r, k)), g) :
        {S.At(Lk.Use, Lk.Name.cmp(k, j), Seen(j, v), _) == Seen(k, Pick(Lk.Name.cmp(k, j), After(o, Count(r, k)), Count(r, k))) : Maybe<&2, Lk.Use>}
      pick.near(Lk.Name.cmp(k, j), o, r, k, {==})
    case False{}:
      Equal.trans(Maybe<&2, Lk.Use>, Look(Lk.Labels.at(Run(r), Cell(k)), k), Seen(k, Count(r, k)), Seen(k, Pick(Lk.Name.cmp(k, Op.name(o)), After(o, Count(r, k)), Count(r, k))), g, pick.far(Lk.Name.cmp(k, Op.name(o)), o, r, k, {==}, eb))

# FACT: one finds each name in use at its bits, with how many objects use it
def at.find(os: Ops(), +k: Name()) -> {Look(Lk.Labels.at(Run(os), Cell(k)), k) == Seen(k, Count(os, k)) : Maybe<&2, Lk.Use>}:
  match os:
    case Nil{}:
      {==}
    case Con{+o, +rest}:
      %Equal.sym(Uses(), Lk.Labels.at(Do(o, Run(rest)), Cell(k)), At(Near(o, Cell(k)), o, Lk.Labels.at(Run(rest), Cell(k))), at.do(o, Run(rest), Cell(k))) : {Look(_, k) == Seen(k, Count(Con{o, rest}, k)) : Maybe<&2, Lk.Use>}
      find.if(Near(o, Cell(k)), o, rest, k, {==}, at.find(rest, Op.name(o)), at.find(rest, k))

# The other names
# ---------------

def Mem(js: Names(), +k: Name()) -> Bool:
  match js:
    case Nil{}:
      False{}
    case Con{j, rest}:
      Bool.or(Cmp.is_eq(Lk.Name.cmp(k, j)), Mem(rest, k))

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
  Lk.Sorted.find(~Name(), ~Lk.Name.cmp, ks, k)

def Ord(ks: Names()) -> Data:
  S.Is(~Name(), ~Lk.Name.cmp, ks)

def sets.at(c: Cmp, b: Bool, +j: Name(), +k: Name(), -m: Maybe<&2, Name()>, ec: {Lk.Name.cmp(k, j) == c : Cmp}) -> {S.At(Name(), c, Some{j}, Also(b, k, m)) == Also(Bool.or(Cmp.is_eq(c), b), k, m) : Maybe<&2, Name()>}:
  match c:
    case EQ{}:
      %O.name.eq(k, j, ec) : {Some{_} == Some{k} : Maybe<&2, Name()>}
      {==}
    case LT{}:
      {==}
    case GT{}:
      {==}

def sets.find(js: Names(), +ks: Names(), +k: Name()) -> {Find(Lk.Names.sets(js, ks), k) == Also(Mem(js, k), k, Find(ks, k)) : Maybe<&2, Name()>}:
  match js:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      Equal.trans(Maybe<&2, Name()>, Find(Lk.Names.sets(Con{j, rest}, ks), k), S.At(Name(), Lk.Name.cmp(k, j), Some{j}, Find(Lk.Names.sets(rest, ks), k)), Also(Mem(Con{j, rest}, k), k, Find(ks, k)),
        S.set.find(~Name(), ~Lk.Name.cmp, ~name.flip, ~name.trans, ~name.same, Lk.Names.sets(rest, ks), j, k),
        (%Equal.sym(Maybe<&2, Name()>, Find(Lk.Names.sets(rest, ks), k), Also(Mem(rest, k), k, Find(ks, k)), sets.find(rest, ks, k)) : {S.At(Name(), Lk.Name.cmp(k, j), Some{j}, _) == Also(Mem(Con{j, rest}, k), k, Find(ks, k)) : Maybe<&2, Name()>};
         sets.at(Lk.Name.cmp(k, j), Mem(rest, k), j, k, Find(ks, k), {==})))

def sets.is(js: Names(), +ks: Names(), h: Ord(ks)) -> Ord(Lk.Names.sets(js, ks)):
  match js:
    case Nil{}:
      h
    case Con{+j, +rest}:
      S.set.is(~Name(), ~Lk.Name.cmp, ~name.flip, ~name.same, Lk.Names.sets(rest, ks), j, sets.is(rest, ks, h))

def cuts.is(js: Names(), +ks: Names(), h: Ord(ks)) -> Ord(Lk.Names.cuts(js, ks)):
  match js:
    case Nil{}:
      h
    case Con{+j, +rest}:
      S.cut.is(~Name(), ~Lk.Name.cmp, ~name.trans, Lk.Names.cuts(rest, ks), j, cuts.is(rest, ks, h))

def cuts.at(c: Cmp, b: Bool, -m: Maybe<&2, Name()>) -> {S.At(Name(), c, None{}, But(b, m)) == But(Bool.or(Cmp.is_eq(c), b), m) : Maybe<&2, Name()>}:
  match c:
    case EQ{}:
      {==}
    case LT{}:
      {==}
    case GT{}:
      {==}

def cuts.find(js: Names(), +ks: Names(), +k: Name(), +h: Ord(ks)) -> {Find(Lk.Names.cuts(js, ks), k) == But(Mem(js, k), Find(ks, k)) : Maybe<&2, Name()>}:
  match js:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      Equal.trans(Maybe<&2, Name()>, Find(Lk.Names.cuts(Con{j, rest}, ks), k), S.At(Name(), Lk.Name.cmp(k, j), None{}, Find(Lk.Names.cuts(rest, ks), k)), But(Mem(Con{j, rest}, k), Find(ks, k)),
        S.cut.find(~Name(), ~Lk.Name.cmp, ~name.flip, ~name.trans, ~name.same, Lk.Names.cuts(rest, ks), j, k, cuts.is(rest, ks, h)),
        (%Equal.sym(Maybe<&2, Name()>, Find(Lk.Names.cuts(rest, ks), k), But(Mem(rest, k), Find(ks, k)), cuts.find(rest, ks, k, h)) : {S.At(Name(), Lk.Name.cmp(k, j), None{}, _) == But(Mem(Con{j, rest}, k), Find(ks, k)) : Maybe<&2, Name()>};
         cuts.at(Lk.Name.cmp(k, j), Mem(rest, k), Find(ks, k))))
