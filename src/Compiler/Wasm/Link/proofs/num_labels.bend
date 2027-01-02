# Link: the labels of a program
# =============================
#
# The labels after a list of operations, each of which says that one object more or less
# uses a name. For the bits of a hash one finds each name in use that has them, with how
# many objects use it (at.find). The others are the names in use that are not the first
# ones with their bits (others.find). So two lists of operations that count the same uses
# give the same labels (at.same, others.same).

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../Names/impl.bend as Nm
import ../../../Names/proof.bend as Np
import ../../Object/impl.bend as Ob
import ../../../../Shared/proofs/kit.bend as K
import ../impl.bend as Lk
import ./num_order.bend as O
import ./num_sorted.bend as S
import ./num_edit.bend as E
import ../../../../Shared/proofs/order.bend as Ord1
import ../../../../Shared/proofs/split.bend as By

def Name() -> Data:
  List<&2, Word(8n)>

def Names() -> Data:
  List<&2, Name()>

def Uses() -> Data:
  List<&2, Lk.Use>

def u32.is(+a: U32, +b: U32, h: {U32.is_eq(a, b) == True{} : Bool}) -> {a == b : U32}:
  Ord1.u32.eq(a, b, E.is.eq(U32.cmp(a, b), h))

# the value of another number stays
def find.far(-V: Data, t: Nm.Trie<V>, +b: U32, +c: U32, +h: U32, +v: Maybe<&2, V>, +g: U32, +hg: {U32.is_eq(h, g) == False{} : Bool}) ->
  {Nm.Trie.find(V, Nm.Trie.put(V, t, b, h, Nil{}, v), c, g, Nil{}) == Nm.Trie.find(V, t, c, g, Nil{}) : Maybe<&2, V>}:
  match t:
    case Nm.Trie.empty{}:
      %Equal.sym(Bool, U32.is_eq(h, g), False{}, hg) : {Nm.Find.if(V, Nm.Same.if(_, Nil{}, Nil{}), Nm.Bit.is_zero(c), v, x => None{}, x => None{}) == None{} : Maybe<&2, V>}
      Np.fi.none(V, Nm.Bit.is_zero(c), v)
    case Nm.Trie.node{+i, +l, +u, +lo, +hi}:
      {\{True: _ => eh2 => (%Equal.sym(Bool, Nm.Node.has(i, l, g, Nil{}), False{}, (%Equal.sym(U32, i, h, u32.is(i, h, By.bool(U32.is_eq(i, h), b2 => @h2: {Nm.Same.if(b2, l, Nil{}) == True{} : Bool} -> {b2 == True{} : Bool}, h2 => {==}, h2 => h2)(eh2))) : {Nm.Same.if(U32.is_eq(_, g), l, Nil{}) == False{} : Bool}; %Equal.sym(Bool, U32.is_eq(h, g), False{}, hg) : {Nm.Same.if(_, l, Nil{}) == False{} : Bool}; {==})) : {Nm.Find.if(V, _, Nm.Bit.is_zero(c), v, x2 => Nm.Trie.find(V, lo, U32.shr(c), g, Nil{}), x2 => Nm.Trie.find(V, hi, U32.shr(c), g, Nil{})) == Nm.Find.if(V, _, Nm.Bit.is_zero(c), u, x2 => Nm.Trie.find(V, lo, U32.shr(c), g, Nil{}), x2 => Nm.Trie.find(V, hi, U32.shr(c), g, Nil{})) : Maybe<&2, V>}; Np.fi.skip(V, Nm.Bit.is_zero(c), v, u, Nm.Trie.find(V, lo, U32.shr(c), g, Nil{}), Nm.Trie.find(V, hi, U32.shr(c), g, Nil{}))); \{False: \{True: eh2 => Np.fi.lo(V, Nm.Node.has(i, l, g, Nil{}), Nm.Bit.is_zero(c), u, Nm.Trie.find(V, Nm.Trie.put(V, lo, U32.shr(b), h, Nil{}, v), U32.shr(c), g, Nil{}), Nm.Trie.find(V, lo, U32.shr(c), g, Nil{}), Nm.Trie.find(V, hi, U32.shr(c), g, Nil{}), find.far(V, lo, U32.shr(b), U32.shr(c), h, v, g, hg)); \{False: eh2 => Np.fi.hi(V, Nm.Node.has(i, l, g, Nil{}), Nm.Bit.is_zero(c), u, Nm.Trie.find(V, Nm.Trie.put(V, hi, U32.shr(b), h, Nil{}, v), U32.shr(c), g, Nil{}), Nm.Trie.find(V, hi, U32.shr(c), g, Nil{}), Nm.Trie.find(V, lo, U32.shr(c), g, Nil{}), find.far(V, hi, U32.shr(b), U32.shr(c), h, v, g, hg)); \{}}}; \{}}} : @has2: Bool -> @zero2: Bool -> @eh2: {Nm.Node.has(i, l, h, Nil{}) == has2 : Bool} -> {Nm.Trie.find(V, Nm.Put.if(V, has2, zero2, x3 => Nm.Trie.node{i, l, v, lo, hi}, x3 => Nm.Trie.node{i, l, u, Nm.Trie.put(V, lo, U32.shr(b), h, Nil{}, v), hi}, x3 => Nm.Trie.node{i, l, u, lo, Nm.Trie.put(V, hi, U32.shr(b), h, Nil{}, v)}), c, g, Nil{}) == Nm.Trie.find(V, Nm.Trie.node{i, l, u, lo, hi}, c, g, Nil{}) : Maybe<&2, V>}}(Nm.Node.has(i, l, h, Nil{}), Nm.Bit.is_zero(b), {==})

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

def Near(o: Op, c: U32) -> Bool:
  U32.is_eq(Cell(Op.name(o)), c)

# FACT: the uses with the bits c after the operation o
def at.do(+o: Op, +ls: Lk.Labels, +c: U32) -> {Lk.Labels.at(Do(o, ls), c) == At(Near(o, c), o, Lk.Labels.at(ls, c)) : Uses()}:
  By.bool(Near(o, c), b => @+e: {U32.is_eq(Cell(Op.name(o)), c) == b : Bool} -> {Lk.Labels.at(Do(o, ls), c) == At(b, o, Lk.Labels.at(ls, c)) : Uses()}, +e => (%u32.is(Cell(Op.name(o)), c, e) : {Lk.Labels.at(Do(o, ls), _) == New(o, Lk.Labels.at(ls, _)) : Uses()}; %Equal.sym(Lk.Labels, Do(o, ls), Lk.Labels.put(Cell(Op.name(o)), Lk.Labels.at(ls, Cell(Op.name(o))), New(o, Lk.Labels.at(ls, Cell(Op.name(o)))), ls), do.is(o, ls)) : {Lk.Labels.at(_, Cell(Op.name(o))) == New(o, Lk.Labels.at(ls, Cell(Op.name(o)))) : Uses()}; at.near(ls, Cell(Op.name(o)), Lk.Labels.at(ls, Cell(Op.name(o))), New(o, Lk.Labels.at(ls, Cell(Op.name(o)))))), +e => (%Equal.sym(Lk.Labels, Do(o, ls), Lk.Labels.put(Cell(Op.name(o)), Lk.Labels.at(ls, Cell(Op.name(o))), New(o, Lk.Labels.at(ls, Cell(Op.name(o)))), ls), do.is(o, ls)) : {Lk.Labels.at(_, c) == Lk.Labels.at(ls, c) : Uses()}; at.far(ls, Cell(Op.name(o)), Lk.Labels.at(ls, Cell(Op.name(o))), New(o, Lk.Labels.at(ls, Cell(Op.name(o)))), c, e)))({==})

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

def cut.all(~A: Data, ~cmp: A -> A -> Cmp, xs: List<&2, A>, +x: A, -p: A -> Data, h: S.All(A, xs, p)) -> S.All(A, Lk.Sorted.cut(~A, ~cmp, xs, x), p):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+y, +rest}:
      (+hy, +hr) = h
      By.cmp(cmp(x, y), c => S.All(A, Lk.Sorted.cut.if(A, c, y, rest, u => Lk.Sorted.cut(~A, ~cmp, rest, x)), p), (hy, hr), hr, (hy, cut.all(~A, ~cmp, rest, x, p, hr)))

# Uses in their order
# -------------------

def Use.name(u: Lk.Use) -> Name():
  match u:
    case Lk.Use{k, _}:
      k

def use.flip(+a: Lk.Use, +b: Lk.Use) -> {Lk.Use.cmp(b, a) == Ord1.flip(Lk.Use.cmp(a, b)) : Cmp}:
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

def name.flip(+a: Name(), +b: Name()) -> {Lk.Name.cmp(b, a) == Ord1.flip(Lk.Name.cmp(a, b)) : Cmp}:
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

def new.order(o: Op, +us: Uses(), h: Is(us)) -> Is(New(o, us)):
  match o:
    case Op.more{+k}:
      S.set.is(~Lk.Use, ~Lk.Use.cmp, ~use.flip, ~use.same, us, Lk.Use.more(Look(us, k), k), h)
    case Op.less{+k}:
      {\{None: S.cut.is(~Lk.Use, ~Lk.Use.cmp, ~use.trans, us, Lk.Use{k, 0n}, h); \{Some: \{Lk.Use: _ => \{Zero: S.cut.is(~Lk.Use, ~Lk.Use.cmp, ~use.trans, us, Lk.Use{k, 0n}, h); \{Succ: \{Zero: S.cut.is(~Lk.Use, ~Lk.Use.cmp, ~use.trans, us, Lk.Use{k, 0n}, h); \{Succ: +p => S.set.is(~Lk.Use, ~Lk.Use.cmp, ~use.flip, ~use.same, us, Lk.Use{k, 1n+p}, h); \{}}}; \{}}}; \{}}; \{}}} : @m2: Maybe<&2, Lk.Use> -> Is(Lk.Uses.less.if(m2, us, k))}(Look(us, k))

# FACT: the uses with the bits c are in their order
def at.is(os: Ops(), +c: U32) -> Is(Lk.Labels.at(Run(os), c)):
  match os:
    case Nil{}:
      Unit{}
    case Con{+o, +rest}:
      %Equal.sym(Uses(), Lk.Labels.at(Do(o, Run(rest)), c), At(Near(o, c), o, Lk.Labels.at(Run(rest), c)), at.do(o, Run(rest), c)) : Is(_)
      By.bool(Near(o, c), b => Is(At(b, o, Lk.Labels.at(Run(rest), c))), new.order(o, Lk.Labels.at(Run(rest), c), at.is(rest, c)), at.is(rest, c))

# the name of the use u has the bits c
def Has(c: U32, u: Lk.Use) -> Data:
  {Cell(Use.name(u)) == c : U32}

def Fit(+c: U32, us: Uses()) -> Data:
  S.All(Lk.Use, us, u => Has(c, u))

def new.fit(o: Op, +us: Uses(), +c: U32, e: {Cell(Op.name(o)) == c : U32}, h: Fit(c, us)) -> Fit(c, New(o, us)):
  match o:
    case Op.more{+k}:
      set.all(~Lk.Use, ~Lk.Use.cmp, us, Lk.Use.more(Look(us, k), k), u => Has(c, u), (%Equal.sym(Name(), Use.name(Lk.Use.more(Look(us, k), k)), k, {\{Some: \{Lk.Use: _ => _ => {==}; \{}}; \{None: {==}; \{}}} : @m2: Maybe<&2, Lk.Use> -> {Use.name(Lk.Use.more(m2, k)) == k : Name()}}(Look(us, k))) : {Cell(_) == c : U32}; e), h)
    case Op.less{+k}:
      {\{None: cut.all(~Lk.Use, ~Lk.Use.cmp, us, Lk.Use{k, 0n}, u2 => Has(c, u2), h); \{Some: \{Lk.Use: _ => \{Zero: cut.all(~Lk.Use, ~Lk.Use.cmp, us, Lk.Use{k, 0n}, u2 => Has(c, u2), h); \{Succ: \{Zero: cut.all(~Lk.Use, ~Lk.Use.cmp, us, Lk.Use{k, 0n}, u2 => Has(c, u2), h); \{Succ: +p => set.all(~Lk.Use, ~Lk.Use.cmp, us, Lk.Use{k, 1n+p}, u2 => Has(c, u2), e, h); \{}}}; \{}}}; \{}}; \{}}} : @m3: Maybe<&2, Lk.Use> -> Fit(c, Lk.Uses.less.if(m3, us, k))}(Look(us, k))

# FACT: all of them have the bits c
def at.fit(os: Ops(), +c: U32) -> Fit(c, Lk.Labels.at(Run(os), c)):
  match os:
    case Nil{}:
      Unit{}
    case Con{+o, +rest}:
      %Equal.sym(Uses(), Lk.Labels.at(Do(o, Run(rest)), c), At(Near(o, c), o, Lk.Labels.at(Run(rest), c)), at.do(o, Run(rest), c)) : Fit(c, _)
      By.bool.of(Near(o, c), b => Fit(c, At(b, o, Lk.Labels.at(Run(rest), c))), e => new.fit(o, Lk.Labels.at(Run(rest), c), c, u32.is(Cell(Op.name(o)), c, e), at.fit(rest, c)), e => at.fit(rest, c))

# FACT: one finds each name in use at its bits, with how many objects use it
def at.find(os: Ops(), +k: Name()) -> {Look(Lk.Labels.at(Run(os), Cell(k)), k) == Seen(k, Count(os, k)) : Maybe<&2, Lk.Use>}:
  match os:
    case Nil{}:
      {==}
    case Con{+o, +rest}:
      %Equal.sym(Uses(), Lk.Labels.at(Do(o, Run(rest)), Cell(k)), At(Near(o, Cell(k)), o, Lk.Labels.at(Run(rest), Cell(k))), at.do(o, Run(rest), Cell(k))) : {Look(_, k) == Seen(k, Count(os, k)) : Maybe<&2, Lk.Use>}
      By.bool.of(Near(o, Cell(k)), b => {Look(At(b, o, Lk.Labels.at(Run(rest), Cell(k))), k) == Seen(k, Pick(Lk.Name.cmp(k, Op.name(o)), After(o, Count(rest, k)), Count(rest, k))) : Maybe<&2, Lk.Use>}, +eb => (+us = Lk.Labels.at(Run(rest), Cell(k)); +j = Op.name(o); +v = After(o, Count(rest, j)); %Equal.sym(Uses(), New(o, us), Put(us, j, v), {\{Op.more: +k2 => +n3 => e3 => By.nat(n3, n2 => @e2: {Look(us, k2) == Seen(k2, n2) : Maybe<&2, Lk.Use>} -> {Lk.Uses.more(us, k2) == Put(us, k2, 1n+n2) : Uses()}, e2 => (%Equal.sym(Maybe<&2, Lk.Use>, Look(us, k2), None{}, e2) : {Lk.Sorted.set(~Lk.Use, ~Lk.Use.cmp, us, Lk.Use.more(_, k2)) == Put(us, k2, 1n) : Uses()}; {==}), +p3 => e2 => (%Equal.sym(Maybe<&2, Lk.Use>, Look(us, k2), Some{Lk.Use{k2, 1n+p3}}, e2) : {Lk.Sorted.set(~Lk.Use, ~Lk.Use.cmp, us, Lk.Use.more(_, k2)) == Put(us, k2, 1n+(1n+p3)) : Uses()}; {==}))(e3); \{Op.less: +k2 => \{Zero: e3 => (%Equal.sym(Maybe<&2, Lk.Use>, Look(us, k2), None{}, e3) : {Lk.Uses.less.if(_, us, k2) == Put(us, k2, 0n) : Uses()}; {==}); \{Succ: \{Zero: e3 => (%Equal.sym(Maybe<&2, Lk.Use>, Look(us, k2), Some{Lk.Use{k2, 1n}}, e3) : {Lk.Uses.less.if(_, us, k2) == Put(us, k2, 0n) : Uses()}; {==}); \{Succ: +p2 => e3 => (%Equal.sym(Maybe<&2, Lk.Use>, Look(us, k2), Some{Lk.Use{k2, 1n+(1n+p2)}}, e3) : {Lk.Uses.less.if(_, us, k2) == Put(us, k2, 1n+p2) : Uses()}; {==}); \{}}}; \{}}}; \{}}} : @o2: Op -> @+n3: Nat -> @e3: {Look(us, Op.name(o2)) == Seen(Op.name(o2), n3) : Maybe<&2, Lk.Use>} -> {New(o2, us) == Put(us, Op.name(o2), After(o2, n3)) : Uses()}}(o, Count(rest, j), (%u32.is(Cell(j), Cell(k), eb) : {Look(Lk.Labels.at(Run(rest), _), j) == Seen(j, Count(rest, j)) : Maybe<&2, Lk.Use>}; at.find(rest, Op.name(o))))) : {Look(_, k) == Seen(k, Pick(Lk.Name.cmp(k, j), After(o, Count(rest, k)), Count(rest, k))) : Maybe<&2, Lk.Use>}; %Equal.sym(Maybe<&2, Lk.Use>, Look(Put(us, j, v), k), S.At(Lk.Use, Lk.Name.cmp(k, j), Seen(j, v), Look(us, k)), By.nat(v, n => {Look(Put(us, j, n), k) == S.At(Lk.Use, Lk.Name.cmp(k, j), Seen(j, n), Look(us, k)) : Maybe<&2, Lk.Use>}, S.cut.find(~Lk.Use, ~Lk.Use.cmp, ~use.flip, ~use.trans, ~use.same, us, Lk.Use{j, 0n}, Lk.Use{k, 0n}, at.is(rest, Cell(k))), +p => S.set.find(~Lk.Use, ~Lk.Use.cmp, ~use.flip, ~use.trans, ~use.same, us, Lk.Use{j, 1n+p}, Lk.Use{k, 0n}))) : {_ == Seen(k, Pick(Lk.Name.cmp(k, j), After(o, Count(rest, k)), Count(rest, k))) : Maybe<&2, Lk.Use>}; %Equal.sym(Maybe<&2, Lk.Use>, Look(us, k), Seen(k, Count(rest, k)), at.find(rest, k)) : {S.At(Lk.Use, Lk.Name.cmp(k, j), Seen(j, v), _) == Seen(k, Pick(Lk.Name.cmp(k, j), After(o, Count(rest, k)), Count(rest, k))) : Maybe<&2, Lk.Use>}; By.cmp(Lk.Name.cmp(k, j), c => @ec: {Lk.Name.cmp(k, Op.name(o)) == c : Cmp} -> {S.At(Lk.Use, c, Seen(Op.name(o), After(o, Count(rest, Op.name(o)))), Seen(k, Count(rest, k))) == Seen(k, Pick(c, After(o, Count(rest, k)), Count(rest, k))) : Maybe<&2, Lk.Use>}, ec => {==}, ec => (%O.name.eq(k, Op.name(o), ec) : {Seen(_, After(o, Count(rest, _))) == Seen(k, After(o, Count(rest, k))) : Maybe<&2, Lk.Use>}; {==}), ec => {==})({==})), +eb => Equal.trans(Maybe<&2, Lk.Use>, Look(Lk.Labels.at(Run(rest), Cell(k)), k), Seen(k, Count(rest, k)), Seen(k, Pick(Lk.Name.cmp(k, Op.name(o)), After(o, Count(rest, k)), Count(rest, k))), at.find(rest, k), By.cmp.of(Lk.Name.cmp(k, Op.name(o)), c2 => {Seen(k, Count(rest, k)) == Seen(k, Pick(c2, After(o, Count(rest, k)), Count(rest, k))) : Maybe<&2, Lk.Use>}, ec2 => {==}, ec2 => K.ft({Seen(k, Count(rest, k)) == Seen(k, After(o, Count(rest, k))) : Maybe<&2, Lk.Use>}, (%Np.u32.refl(Cell(k)) : {_ == False{} : Bool}; (%Equal.sym(Name(), k, Op.name(o), O.name.eq(k, Op.name(o), ec2)) : {U32.is_eq(Cell(_), Cell(k)) == False{} : Bool}; eb) : {True{} == False{} : Bool})), ec2 => {==})))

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

def sets.find(js: Names(), +ks: Names(), +k: Name()) -> {Find(Lk.Names.sets(js, ks), k) == Also(Mem(js, k), k, Find(ks, k)) : Maybe<&2, Name()>}:
  match js:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      Equal.trans(Maybe<&2, Name()>, Find(Lk.Names.sets(js, ks), k), S.At(Name(), Lk.Name.cmp(k, j), Some{j}, Find(Lk.Names.sets(rest, ks), k)), Also(Mem(js, k), k, Find(ks, k)),
        S.set.find(~Name(), ~Lk.Name.cmp, ~name.flip, ~name.trans, ~name.same, Lk.Names.sets(rest, ks), j, k),
        (%Equal.sym(Maybe<&2, Name()>, Find(Lk.Names.sets(rest, ks), k), Also(Mem(rest, k), k, Find(ks, k)), sets.find(rest, ks, k)) : {S.At(Name(), Lk.Name.cmp(k, j), Some{j}, _) == Also(Mem(js, k), k, Find(ks, k)) : Maybe<&2, Name()>};
         By.cmp.of(Lk.Name.cmp(k, j), c => {S.At(Name(), c, Some{j}, Also(Mem(rest, k), k, Find(ks, k))) == Also(Bool.or(Cmp.is_eq(c), Mem(rest, k)), k, Find(ks, k)) : Maybe<&2, Name()>}, ec => {==}, ec => (%O.name.eq(k, j, ec) : {Some{_} == Some{k} : Maybe<&2, Name()>}; {==}), ec => {==})))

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

def cuts.find(js: Names(), +ks: Names(), +k: Name(), +h: Ord(ks)) -> {Find(Lk.Names.cuts(js, ks), k) == But(Mem(js, k), Find(ks, k)) : Maybe<&2, Name()>}:
  match js:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      Equal.trans(Maybe<&2, Name()>, Find(Lk.Names.cuts(js, ks), k), S.At(Name(), Lk.Name.cmp(k, j), None{}, Find(Lk.Names.cuts(rest, ks), k)), But(Mem(js, k), Find(ks, k)),
        S.cut.find(~Name(), ~Lk.Name.cmp, ~name.flip, ~name.trans, ~name.same, Lk.Names.cuts(rest, ks), j, k, cuts.is(rest, ks, h)),
        (%Equal.sym(Maybe<&2, Name()>, Find(Lk.Names.cuts(rest, ks), k), But(Mem(rest, k), Find(ks, k)), cuts.find(rest, ks, k, h)) : {S.At(Name(), Lk.Name.cmp(k, j), None{}, _) == But(Mem(js, k), Find(ks, k)) : Maybe<&2, Name()>};
         By.cmp(Lk.Name.cmp(k, j), c => {S.At(Name(), c, None{}, But(Mem(rest, k), Find(ks, k))) == But(Bool.or(Cmp.is_eq(c), Mem(rest, k)), Find(ks, k)) : Maybe<&2, Name()>}, {==}, {==}, {==})))

# a name with other bits is not there
def mem.cell(us: Uses(), +k: Name(), +d: U32, h: Fit(d, us), +e: {U32.is_eq(d, Cell(k)) == False{} : Bool}) -> {Mem(Lk.Uses.names(us), k) == False{} : Bool}:
  match us:
    case Nil{}:
      {==}
    case Con{Lk.Use{+j, _}, +rest}:
      (hj, hr) = h
      %Equal.sym(Bool, Cmp.is_eq(Lk.Name.cmp(k, j)), False{}, By.cmp.of(Lk.Name.cmp(k, j), c => {Cmp.is_eq(c) == False{} : Bool}, ec => {==}, ec => K.ft({True{} == False{} : Bool}, (%Np.u32.refl(Cell(k)) : {_ == False{} : Bool}; (%Equal.trans(U32, d, Cell(j), Cell(k), Equal.sym(U32, Cell(j), d, hj), Equal.cong(Name(), U32, i => Cell(i), j, k, Equal.sym(Name(), k, j, O.name.eq(k, j, ec)))) : {U32.is_eq(_, Cell(k)) == False{} : Bool}; e) : {True{} == False{} : Bool})), ec => {==})) : {Bool.or(_, Mem(Lk.Uses.names(rest), k)) == False{} : Bool}
      mem.cell(rest, k, d, hr, e)

def rest.cell(us: Uses(), +k: Name(), +d: U32, h: Fit(d, us), +e: {U32.is_eq(d, Cell(k)) == False{} : Bool}) -> {Mem(Lk.Uses.rest(us), k) == False{} : Bool}:
  match us:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      (_, hr) = h
      mem.cell(rest, k, d, hr, e)

# the others after the operation o
def Rest(+o: Op, +ls: Lk.Labels) -> Names():
  +us = Lk.Labels.at(ls, Cell(Op.name(o)))
  Lk.Names.sets(Lk.Uses.rest(New(o, us)), Lk.Names.cuts(Lk.Uses.rest(us), Lk.Labels.others(ls)))

def others.do(+o: Op, +ls: Lk.Labels) -> {Lk.Labels.others(Do(o, ls)) == Rest(o, ls) : Names()}:
  %Equal.sym(Lk.Labels, Do(o, ls), Lk.Labels.put(Cell(Op.name(o)), Lk.Labels.at(ls, Cell(Op.name(o))), New(o, Lk.Labels.at(ls, Cell(Op.name(o)))), ls), do.is(o, ls)) : {Lk.Labels.others(_) == Rest(o, ls) : Names()}
  {\{Lk.Labels: _ => _ => {==}; \{}} : @ls2: Lk.Labels -> {Lk.Labels.others(Lk.Labels.put(Cell(Op.name(o)), Lk.Labels.at(ls, Cell(Op.name(o))), New(o, Lk.Labels.at(ls, Cell(Op.name(o)))), ls2)) == Lk.Names.sets(Lk.Uses.rest(New(o, Lk.Labels.at(ls, Cell(Op.name(o))))), Lk.Names.cuts(Lk.Uses.rest(Lk.Labels.at(ls, Cell(Op.name(o)))), Lk.Labels.others(ls2))) : Names()}}(ls)

# FACT: the others are in their order
def others.is(os: Ops()) -> Ord(Lk.Labels.others(Run(os))):
  match os:
    case Nil{}:
      Unit{}
    case Con{+o, +rest}:
      %Equal.sym(Names(), Lk.Labels.others(Do(o, Run(rest))), Rest(o, Run(rest)), others.do(o, Run(rest))) : Ord(_)
      sets.is(Lk.Uses.rest(New(o, Lk.Labels.at(Run(rest), Cell(Op.name(o))))), Lk.Names.cuts(Lk.Uses.rest(Lk.Labels.at(Run(rest), Cell(Op.name(o)))), Lk.Labels.others(Run(rest))),
        cuts.is(Lk.Uses.rest(Lk.Labels.at(Run(rest), Cell(Op.name(o)))), Lk.Labels.others(Run(rest)), others.is(rest)))

# whether k is in use and not the first one with its bits
def Late(+ls: Lk.Labels, +k: Name()) -> Bool:
  Mem(Lk.Uses.rest(Lk.Labels.at(ls, Cell(k))), k)

# FACT: the others are the names in use that are not the first ones with their bits
def others.find(os: Ops(), +k: Name()) -> {Find(Lk.Labels.others(Run(os)), k) == Also(Late(Run(os), k), k, None{}) : Maybe<&2, Name()>}:
  match os:
    case Nil{}:
      {==}
    case Con{+o, +rest}:
      +us = Lk.Labels.at(Run(rest), Cell(Op.name(o)))
      +ks = Lk.Labels.others(Run(rest))
      %Equal.sym(Names(), Lk.Labels.others(Do(o, Run(rest))), Rest(o, Run(rest)), others.do(o, Run(rest))) : {Find(_, k) == Also(Late(Run(os), k), k, None{}) : Maybe<&2, Name()>}
      %Equal.sym(Uses(), Lk.Labels.at(Do(o, Run(rest)), Cell(k)), At(Near(o, Cell(k)), o, Lk.Labels.at(Run(rest), Cell(k))), at.do(o, Run(rest), Cell(k))) : {Find(Rest(o, Run(rest)), k) == Also(Mem(Lk.Uses.rest(_), k), k, None{}) : Maybe<&2, Name()>}
      %Equal.sym(Maybe<&2, Name()>, Find(Rest(o, Run(rest)), k), Also(Mem(Lk.Uses.rest(New(o, us)), k), k, Find(Lk.Names.cuts(Lk.Uses.rest(us), ks), k)), sets.find(Lk.Uses.rest(New(o, us)), Lk.Names.cuts(Lk.Uses.rest(us), ks), k)) :
        {_ == Also(Mem(Lk.Uses.rest(At(Near(o, Cell(k)), o, Lk.Labels.at(Run(rest), Cell(k)))), k), k, None{}) : Maybe<&2, Name()>}
      %Equal.sym(Maybe<&2, Name()>, Find(Lk.Names.cuts(Lk.Uses.rest(us), ks), k), But(Mem(Lk.Uses.rest(us), k), Find(ks, k)), cuts.find(Lk.Uses.rest(us), ks, k, others.is(rest))) :
        {Also(Mem(Lk.Uses.rest(New(o, us)), k), k, _) == Also(Mem(Lk.Uses.rest(At(Near(o, Cell(k)), o, Lk.Labels.at(Run(rest), Cell(k)))), k), k, None{}) : Maybe<&2, Name()>}
      By.bool.of(Near(o, Cell(k)), b => {Also(Mem(Lk.Uses.rest(New(o, Lk.Labels.at(Run(rest), Cell(Op.name(o))))), k), k, But(Mem(Lk.Uses.rest(Lk.Labels.at(Run(rest), Cell(Op.name(o)))), k), Find(Lk.Labels.others(Run(rest)), k))) == Also(Mem(Lk.Uses.rest(At(b, o, Lk.Labels.at(Run(rest), Cell(k)))), k), k, None{}) : Maybe<&2, Name()>}, +eb => (%Equal.sym(Maybe<&2, Name()>, Find(Lk.Labels.others(Run(rest)), k), Also(Late(Run(rest), k), k, None{}), others.find(rest, k)) : {Also(Mem(Lk.Uses.rest(New(o, Lk.Labels.at(Run(rest), Cell(Op.name(o))))), k), k, But(Mem(Lk.Uses.rest(Lk.Labels.at(Run(rest), Cell(Op.name(o)))), k), _)) == Also(Mem(Lk.Uses.rest(New(o, Lk.Labels.at(Run(rest), Cell(k)))), k), k, None{}) : Maybe<&2, Name()>}; %Equal.sym(U32, Cell(Op.name(o)), Cell(k), u32.is(Cell(Op.name(o)), Cell(k), eb)) : {Also(Mem(Lk.Uses.rest(New(o, Lk.Labels.at(Run(rest), _))), k), k, But(Mem(Lk.Uses.rest(Lk.Labels.at(Run(rest), _)), k), Also(Late(Run(rest), k), k, None{}))) == Also(Mem(Lk.Uses.rest(New(o, Lk.Labels.at(Run(rest), Cell(k)))), k), k, None{}) : Maybe<&2, Name()>}; Equal.cong(Maybe<&2, Name()>, Maybe<&2, Name()>, m => Also(Mem(Lk.Uses.rest(New(o, Lk.Labels.at(Run(rest), Cell(k)))), k), k, m), But(Late(Run(rest), k), Also(Late(Run(rest), k), k, None{})), None{}, By.bool(Late(Run(rest), k), b2 => {But(b2, Also(b2, k, None{})) == None{} : Maybe<&2, Name()>}, {==}, {==}))), +eb => (+us2 = Lk.Labels.at(Run(rest), Cell(Op.name(o))); %Equal.sym(Bool, Mem(Lk.Uses.rest(New(o, us2)), k), False{}, rest.cell(New(o, us2), k, Cell(Op.name(o)), new.fit(o, us2, Cell(Op.name(o)), {==}, at.fit(rest, Cell(Op.name(o)))), eb)) : {Also(_, k, But(Mem(Lk.Uses.rest(us2), k), Find(Lk.Labels.others(Run(rest)), k))) == Also(Late(Run(rest), k), k, None{}) : Maybe<&2, Name()>}; %Equal.sym(Bool, Mem(Lk.Uses.rest(us2), k), False{}, rest.cell(us2, k, Cell(Op.name(o)), at.fit(rest, Cell(Op.name(o))), eb)) : {But(_, Find(Lk.Labels.others(Run(rest)), k)) == Also(Late(Run(rest), k), k, None{}) : Maybe<&2, Name()>}; others.find(rest, k)))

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
      ((%Equal.sym(Maybe<&2, A>, Lk.Sorted.find(~A, ~cmp, Con{x, rest}, z), Lk.Sorted.find(~A, ~cmp, rest, z), S.after(~A, ~cmp, ~flip, x, rest, z, lz)) : {_ == Some{z} : Maybe<&2, A>}; hz), lift(~A, ~cmp, ~flip, more, x, rest, lr, hr))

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
      ((%Equal.sym(Cmp, cmp(y, y), EQ{}, refl(y)) : {Lk.Sorted.find.if(A, _, y, u => Lk.Sorted.find(~A, ~cmp, rest, y)) == Some{y} : Maybe<&2, A>}; {==}),
        lift(~A, ~cmp, ~flip, rest, y, rest, S.lows(~A, ~cmp, ~trans, rest, y, lo, ir), own(~A, ~cmp, ~flip, ~trans, ~refl, rest, ir)))

def use.refl(+a: Lk.Use) -> {Lk.Use.cmp(a, a) == EQ{} : Cmp}:
  match a:
    case Lk.Use{+k, _}:
      O.name.refl(k)

def name.refl(+a: Name()) -> {Lk.Name.cmp(a, a) == EQ{} : Cmp}:
  O.name.refl(a)

# the names of the operations os
def Of(os: Ops()) -> Names():
  match os:
    case Nil{}:
      os
    case Con{o, rest}:
      Con{Op.name(o), Of(rest)}

# for the names of a, a and b count the same uses
def Half(+a: Ops(), +b: Ops()) -> Data:
  S.All(Name(), Of(a), k => {Count(a, k) == Count(b, k) : Nat})

# a and b count the same uses
def Agree(+a: Ops(), +b: Ops()) -> Data:
  K.P2(Half(a, b), Half(b, a))

# a name that is in use is the name of an operation
def all.at(os: Ops(), +k: Name(), +n: Nat, -p: Name() -> Data, h: S.All(Name(), Of(os), p), e: {Count(os, k) == 1n+n : Nat}) -> p(k):
  match os:
    case Nil{}:
      K.ft(p(k), Equal.cong(Nat, Bool, m => Nat.is_eq(m, 0n), 0n, 1n+n, e))
    case Con{+o, +rest}:
      (ho, +hr) = h
      By.cmp.of(Lk.Name.cmp(k, Op.name(o)), c => @e2: {Pick(c, After(o, Count(rest, k)), Count(rest, k)) == 1n+n : Nat} -> p(k), ec => e2 => all.at(rest, k, n, p, hr, e2), ec => e2 => (%Equal.sym(Name(), k, Op.name(o), O.name.eq(k, Op.name(o), ec)) : p(_); ho), ec => e2 => all.at(rest, k, n, p, hr, e2))(e)

# the count of a use says nothing about where it is
def look.any(us: Uses(), +k: Name(), +n: Nat) -> {Lk.Sorted.find(~Lk.Use, ~Lk.Use.cmp, us, Lk.Use{k, n}) == Look(us, k) : Maybe<&2, Lk.Use>}:
  match us:
    case Nil{}:
      {==}
    case Con{Lk.Use{+j, +m}, +rest}:
      Equal.cong(Maybe<&2, Lk.Use>, Maybe<&2, Lk.Use>, r => Lk.Sorted.find.if(Lk.Use, Lk.Name.cmp(k, j), Lk.Use{j, m}, u => r), Lk.Sorted.find(~Lk.Use, ~Lk.Use.cmp, rest, Lk.Use{k, n}), Look(rest, k), look.any(rest, k, n))

def same.at(us: Uses(), +a: Ops(), +b: Ops(), +c: U32, +g: Half(a, b), f: Fit(c, us), h: S.All(Lk.Use, us, x => S.Has(~Lk.Use, ~Lk.Use.cmp, Lk.Labels.at(Run(a), c), x))) -> S.All(Lk.Use, us, x => S.Has(~Lk.Use, ~Lk.Use.cmp, Lk.Labels.at(Run(b), c), x)):
  match us:
    case Nil{}:
      Unit{}
    case Con{Lk.Use{+k, +n}, +rest}:
      (+fk, fr) = f
      (hk, hr) = h
      ((%Equal.sym(Maybe<&2, Lk.Use>, Lk.Sorted.find(~Lk.Use, ~Lk.Use.cmp, Lk.Labels.at(Run(b), c), Lk.Use{k, n}), Look(Lk.Labels.at(Run(b), c), k), look.any(Lk.Labels.at(Run(b), c), k, n)) : {_ == Some{Lk.Use{k, n}} : Maybe<&2, Lk.Use>}; %fk : {Look(Lk.Labels.at(Run(b), _), k) == Some{Lk.Use{k, n}} : Maybe<&2, Lk.Use>}; %Equal.sym(Maybe<&2, Lk.Use>, Look(Lk.Labels.at(Run(b), Cell(k)), k), Seen(k, Count(b, k)), at.find(b, k)) : {_ == Some{Lk.Use{k, n}} : Maybe<&2, Lk.Use>}; By.nat.of(Count(a, k), n2 => @h2: {Seen(k, n2) == Some{Lk.Use{k, n}} : Maybe<&2, Lk.Use>} -> {Seen(k, Count(b, k)) == Some{Lk.Use{k, n}} : Maybe<&2, Lk.Use>}, +e2 => h2 => K.none.some(Lk.Use, {Seen(k, Count(b, k)) == Some{Lk.Use{k, n}} : Maybe<&2, Lk.Use>}, Lk.Use{k, n}, h2), +m => +e2 => h2 => (%Equal.trans(Nat, 1n+m, Count(a, k), Count(b, k), Equal.sym(Nat, Count(a, k), 1n+m, e2), all.at(a, k, m, i => {Count(a, i) == Count(b, i) : Nat}, g, e2)) : {Seen(k, _) == Some{Lk.Use{k, n}} : Maybe<&2, Lk.Use>}; h2))((%at.find(a, k) : {_ == Some{Lk.Use{k, n}} : Maybe<&2, Lk.Use>}; (%look.any(Lk.Labels.at(Run(a), Cell(k)), k, n) : {_ == Some{Lk.Use{k, n}} : Maybe<&2, Lk.Use>}; (%Equal.sym(U32, Cell(k), c, fk) : {Lk.Sorted.find(~Lk.Use, ~Lk.Use.cmp, Lk.Labels.at(Run(a), _), Lk.Use{k, n}) == Some{Lk.Use{k, n}} : Maybe<&2, Lk.Use>}; hk))))), same.at(rest, a, b, c, g, fr, hr))

# FACT: when a and b count the same uses, the labels with some bits are the same
def at.same(+a: Ops(), +b: Ops(), +c: U32, g: Agree(a, b)) -> {Lk.Labels.at(Run(a), c) == Lk.Labels.at(Run(b), c) : Uses()}:
  (+g1, +g2) = g
  +x = Lk.Labels.at(Run(a), c)
  +y = Lk.Labels.at(Run(b), c)
  S.ext(~Lk.Use, ~Lk.Use.cmp, ~use.flip, ~use.trans, x, y, at.is(a, c), at.is(b, c),
    same.at(x, a, b, c, g1, at.fit(a, c), own(~Lk.Use, ~Lk.Use.cmp, ~use.flip, ~use.trans, ~use.refl, x, at.is(a, c))),
    same.at(y, b, a, c, g2, at.fit(b, c), own(~Lk.Use, ~Lk.Use.cmp, ~use.flip, ~use.trans, ~use.refl, y, at.is(b, c))))

def same.others(js: Names(), +a: Ops(), +b: Ops(), +g: Agree(a, b), h: S.All(Name(), js, k => S.Has(~Name(), ~Lk.Name.cmp, Lk.Labels.others(Run(a)), k))) -> S.All(Name(), js, k => S.Has(~Name(), ~Lk.Name.cmp, Lk.Labels.others(Run(b)), k)):
  match js:
    case Nil{}:
      Unit{}
    case Con{+k, +rest}:
      (hk, hr) = h
      ((%Equal.sym(Maybe<&2, Name()>, Find(Lk.Labels.others(Run(b)), k), Also(Late(Run(b), k), k, None{}), others.find(b, k)) : {_ == Some{k} : Maybe<&2, Name()>};
        (%at.same(a, b, Cell(k), g) : {Also(Mem(Lk.Uses.rest(_), k), k, None{}) == Some{k} : Maybe<&2, Name()>};
         (%others.find(a, k) : {_ == Some{k} : Maybe<&2, Name()>}; hk))),
       same.others(rest, a, b, g, hr))

# FACT: and the others are the same
def others.same(+a: Ops(), +b: Ops(), +g: Agree(a, b)) -> {Lk.Labels.others(Run(a)) == Lk.Labels.others(Run(b)) : Names()}:
  (+g1, +g2) = g
  +x = Lk.Labels.others(Run(a))
  +y = Lk.Labels.others(Run(b))
  S.ext(~Name(), ~Lk.Name.cmp, ~name.flip, ~name.trans, x, y, others.is(a), others.is(b),
    same.others(x, a, b, (g1, g2), own(~Name(), ~Lk.Name.cmp, ~name.flip, ~name.trans, ~name.refl, x, others.is(a))),
    same.others(y, b, a, (g2, g1), own(~Name(), ~Lk.Name.cmp, ~name.flip, ~name.trans, ~name.refl, y, others.is(b))))

# Tables as operations
# --------------------

# one object more has the names of t, then r
def More(t: Nm.Trie<Ob.Place>, r: Ops()) -> Ops():
  match t:
    case Nm.Trie.empty{}:
      r
    case Nm.Trie.node{_, k, _, lo, hi}:
      More(hi, More(lo, Con{Op.more{k}, r}))

# one object less has them
def Fewer(t: Nm.Trie<Ob.Place>, r: Ops()) -> Ops():
  match t:
    case Nm.Trie.empty{}:
      r
    case Nm.Trie.node{_, k, _, lo, hi}:
      Fewer(hi, Fewer(lo, Con{Op.less{k}, r}))

def run.more(t: Nm.Trie<Ob.Place>, +r: Ops()) -> {Run(More(t, r)) == Lk.Labels.more(t, Run(r)) : Lk.Labels}:
  match t:
    case Nm.Trie.empty{}:
      {==}
    case Nm.Trie.node{_, +k, _, +lo, +hi}:
      Equal.trans(Lk.Labels, Run(More(hi, More(lo, Con{Op.more{k}, r}))), Lk.Labels.more(hi, Run(More(lo, Con{Op.more{k}, r}))), Lk.Labels.more(hi, Lk.Labels.more(lo, Run(Con{Op.more{k}, r}))),
        run.more(hi, More(lo, Con{Op.more{k}, r})), Equal.cong(Lk.Labels, Lk.Labels, l => Lk.Labels.more(hi, l), Run(More(lo, Con{Op.more{k}, r})), Lk.Labels.more(lo, Run(Con{Op.more{k}, r})), run.more(lo, Con{Op.more{k}, r})))

def run.less(t: Nm.Trie<Ob.Place>, +r: Ops()) -> {Run(Fewer(t, r)) == Lk.Labels.less(t, Run(r)) : Lk.Labels}:
  match t:
    case Nm.Trie.empty{}:
      {==}
    case Nm.Trie.node{_, +k, _, +lo, +hi}:
      Equal.trans(Lk.Labels, Run(Fewer(hi, Fewer(lo, Con{Op.less{k}, r}))), Lk.Labels.less(hi, Run(Fewer(lo, Con{Op.less{k}, r}))), Lk.Labels.less(hi, Lk.Labels.less(lo, Run(Con{Op.less{k}, r}))),
        run.less(hi, Fewer(lo, Con{Op.less{k}, r})), Equal.cong(Lk.Labels, Lk.Labels, l => Lk.Labels.less(hi, l), Run(Fewer(lo, Con{Op.less{k}, r})), Lk.Labels.less(lo, Run(Con{Op.less{k}, r})), run.less(lo, Con{Op.less{k}, r})))

# how many nodes of t have the name k
def Nodes(t: Nm.Trie<Ob.Place>, +k: Name()) -> Nat:
  match t:
    case Nm.Trie.empty{}:
      0n
    case Nm.Trie.node{_, j, _, lo, hi}:
      Nat.add(Nodes(hi, k), Nat.add(Nodes(lo, k), Pick(Lk.Name.cmp(k, j), 1n, 0n)))

# FACT: how many objects use k after one more has the names of t
def count.more(t: Nm.Trie<Ob.Place>, +r: Ops(), +k: Name()) -> {Count(More(t, r), k) == Nat.add(Nodes(t, k), Count(r, k)) : Nat}:
  match t:
    case Nm.Trie.empty{}:
      {==}
    case Nm.Trie.node{_, +j, _, +lo, +hi}:
      +p = Pick(Lk.Name.cmp(k, j), 1n, 0n)
      +n = Count(r, k)
      %Equal.sym(Nat, Count(More(hi, More(lo, Con{Op.more{j}, r})), k), Nat.add(Nodes(hi, k), Count(More(lo, Con{Op.more{j}, r}), k)), count.more(hi, More(lo, Con{Op.more{j}, r}), k)) :
        {_ == Nat.add(Nat.add(Nodes(hi, k), Nat.add(Nodes(lo, k), p)), n) : Nat}
      %Equal.sym(Nat, Count(More(lo, Con{Op.more{j}, r}), k), Nat.add(Nodes(lo, k), Count(Con{Op.more{j}, r}, k)), count.more(lo, Con{Op.more{j}, r}, k)) :
        {Nat.add(Nodes(hi, k), _) == Nat.add(Nat.add(Nodes(hi, k), Nat.add(Nodes(lo, k), p)), n) : Nat}
      %Equal.sym(Nat, Pick(Lk.Name.cmp(k, j), 1n+n, n), Nat.add(p, n), By.cmp(Lk.Name.cmp(k, j), c => {Pick(c, 1n+n, n) == Nat.add(Pick(c, 1n, 0n), n) : Nat}, {==}, {==}, {==})) : {Nat.add(Nodes(hi, k), Nat.add(Nodes(lo, k), _)) == Nat.add(Nat.add(Nodes(hi, k), Nat.add(Nodes(lo, k), p)), n) : Nat}
      %Equal.sym(Nat, Nat.add(Nat.add(Nodes(hi, k), Nat.add(Nodes(lo, k), p)), n), Nat.add(Nodes(hi, k), Nat.add(Nat.add(Nodes(lo, k), p), n)), K.add.assoc(Nodes(hi, k), Nat.add(Nodes(lo, k), p), n)) :
        {Nat.add(Nodes(hi, k), Nat.add(Nodes(lo, k), Nat.add(p, n))) == _ : Nat}
      Equal.cong(Nat, Nat, m => Nat.add(Nodes(hi, k), m), Nat.add(Nodes(lo, k), Nat.add(p, n)), Nat.add(Nat.add(Nodes(lo, k), p), n), Equal.sym(Nat, Nat.add(Nat.add(Nodes(lo, k), p), n), Nat.add(Nodes(lo, k), Nat.add(p, n)), K.add.assoc(Nodes(lo, k), p, n)))

def sub.two(a: Nat, b: Nat, +c: Nat) -> {Nat.sub(Nat.sub(a, b), c) == Nat.sub(a, Nat.add(b, c)) : Nat}:
  match a b:
    case +n 0n:
      %Equal.sym(Nat, Nat.sub(n, 0n), n, K.sub.zero(n)) : {Nat.sub(_, c) == Nat.sub(n, c) : Nat}
      {==}
    case 0n 1n+_:
      By.nat(c, c2 => {Nat.sub(0n, c2) == 0n : Nat}, {==}, _ => {==})
    case 1n+p 1n+q:
      sub.two(p, q, c)

# FACT: and after one less has them
def count.less(t: Nm.Trie<Ob.Place>, +r: Ops(), +k: Name()) -> {Count(Fewer(t, r), k) == Nat.sub(Count(r, k), Nodes(t, k)) : Nat}:
  match t:
    case Nm.Trie.empty{}:
      Equal.sym(Nat, Nat.sub(Count(r, k), 0n), Count(r, k), K.sub.zero(Count(r, k)))
    case Nm.Trie.node{_, +j, _, +lo, +hi}:
      +p = Pick(Lk.Name.cmp(k, j), 1n, 0n)
      +n = Count(r, k)
      %Equal.sym(Nat, Count(Fewer(hi, Fewer(lo, Con{Op.less{j}, r})), k), Nat.sub(Count(Fewer(lo, Con{Op.less{j}, r}), k), Nodes(hi, k)), count.less(hi, Fewer(lo, Con{Op.less{j}, r}), k)) :
        {_ == Nat.sub(n, Nat.add(Nodes(hi, k), Nat.add(Nodes(lo, k), p))) : Nat}
      %Equal.sym(Nat, Count(Fewer(lo, Con{Op.less{j}, r}), k), Nat.sub(Count(Con{Op.less{j}, r}, k), Nodes(lo, k)), count.less(lo, Con{Op.less{j}, r}, k)) :
        {Nat.sub(_, Nodes(hi, k)) == Nat.sub(n, Nat.add(Nodes(hi, k), Nat.add(Nodes(lo, k), p))) : Nat}
      %Equal.sym(Nat, Pick(Lk.Name.cmp(k, j), Less(n), n), Nat.sub(n, p), {\{EQ: \{Zero: {==}; \{Succ: +m => Equal.sym(Nat, Nat.sub(m, 0n), m, K.sub.zero(m)); \{}}}; \{LT: +m => Equal.sym(Nat, Nat.sub(m, 0n), m, K.sub.zero(m)); \{GT: +m => Equal.sym(Nat, Nat.sub(m, 0n), m, K.sub.zero(m)); \{}}}} : @c2: Cmp -> @n2: Nat -> {Pick(c2, Less(n2), n2) == Nat.sub(n2, Pick(c2, 1n, 0n)) : Nat}}(Lk.Name.cmp(k, j), n)) : {Nat.sub(Nat.sub(_, Nodes(lo, k)), Nodes(hi, k)) == Nat.sub(n, Nat.add(Nodes(hi, k), Nat.add(Nodes(lo, k), p))) : Nat}
      %Equal.sym(Nat, Nat.sub(Nat.sub(n, p), Nodes(lo, k)), Nat.sub(n, Nat.add(p, Nodes(lo, k))), sub.two(n, p, Nodes(lo, k))) : {Nat.sub(_, Nodes(hi, k)) == Nat.sub(n, Nat.add(Nodes(hi, k), Nat.add(Nodes(lo, k), p))) : Nat}
      %Equal.sym(Nat, Nat.sub(Nat.sub(n, Nat.add(p, Nodes(lo, k))), Nodes(hi, k)), Nat.sub(n, Nat.add(Nat.add(p, Nodes(lo, k)), Nodes(hi, k))), sub.two(n, Nat.add(p, Nodes(lo, k)), Nodes(hi, k))) :
        {_ == Nat.sub(n, Nat.add(Nodes(hi, k), Nat.add(Nodes(lo, k), p))) : Nat}
      %K.add.comm(p, Nodes(lo, k)) : {Nat.sub(n, Nat.add(Nat.add(p, Nodes(lo, k)), Nodes(hi, k))) == Nat.sub(n, Nat.add(Nodes(hi, k), _)) : Nat}
      %K.add.comm(Nat.add(p, Nodes(lo, k)), Nodes(hi, k)) : {Nat.sub(n, Nat.add(Nat.add(p, Nodes(lo, k)), Nodes(hi, k))) == Nat.sub(n, _) : Nat}
      {==}
