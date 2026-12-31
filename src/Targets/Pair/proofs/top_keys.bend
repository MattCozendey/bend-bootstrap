# The keys of a tree come once
# ============================
#
# The replay frees all bodies at once, and the host frees a range only once.

import Base
import ../../../Shared/tree.bend as Tr
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/tree_all.bend as Ta
import ../../shared/target.bend as T
import ../Model/host.bend as H
import ../control.bend as C
import ../link.bend as L
import ../nest.bend as N
import ../top.bend as To
import ./link/keys.bend as Ks
import ./top_mem.bend as M
import ./top_heap.bend as He

def bit(b: Bool) -> Nat:
  match b:
    case True{}: 1n
    case False{}: 0n

# how often k is in ks
def count(ks: L.Us(), +k: U32) -> Nat:
  match ks:
    case Nil{}: 0n
    case Con{j, rest}: Nat.add(bit(U32.is_eq(j, k)), count(rest, k))

# Two ways to a number
# --------------------

def Way() -> Data:
  Ks.Way()

def KM() -> Data:
  Maybe<&2, U32>

# the number k is j after the way p, and the last step before it was b
def Through(+b: Bool, +p: Way(), +k: U32) -> Data:
  M.Ex(U32, j => K.P2({Ta.Path.key(p, j) == Some{k} : KM()}, K.P2({U32.is_zero(j) == False{} : Bool}, {Tr.Key.is_odd(U32.sub(j, 1)) == b : Bool})))

type Step<-A: Data, -B: Data, -C: Data> is Data:
  Step{z: A, o: B, s: C}

def step.of(-A: Data, -B: Data, -C: Data, h: A & (B & C)) -> Step<A, B, C>:
  (z, r) = h
  (o, s) = r
  Step{z, o, s}

def Stepped(+b: Bool, +m: U32, +k: U32) -> Data:
  Step<{U32.is_zero(k) == False{} : Bool}, {Tr.Key.is_odd(U32.sub(k, 1)) == b : Bool}, {U32.shr(U32.sub(k, 1)) == m : U32}>

def stepped(+b: Bool, +m: U32, +k: U32, h: {Ta.u32.unstep(b, m) == Some{k} : KM()}) -> Stepped(b, m, k):
  step.of({U32.is_zero(k) == False{} : Bool}, {Tr.Key.is_odd(U32.sub(k, 1)) == b : Bool}, {U32.shr(U32.sub(k, 1)) == m : U32}, Ta.unstep.inv(b, m, k, h))

def through.some(+b: Bool, +p: Way(), +m: U32, +j: U32, +k: U32, h: {Ta.Path.key(p, j) == Some{k} : KM()}, s: Stepped(b, m, j)) -> Through(b, p, k):
  match s:
    case Step{z, o, _}: Tuple{j, Tuple{h, Tuple{z, o}}}

def inj.some(+b: Bool, +m: U32, +n: U32, +i: U32, +j: U32, e: {i == j : U32}, s: Stepped(b, m, i), t: Stepped(b, n, j)) -> {m == n : U32}:
  match s t:
    case Step{_, _, a} Step{_, _, c}:
      K.trans3(U32, m, U32.shr(U32.sub(i, 1)), U32.shr(U32.sub(j, 1)), n, Equal.sym(U32, U32.shr(U32.sub(i, 1)), m, a), Equal.cong(U32, U32, z => U32.shr(U32.sub(z, 1)), i, j, e), c)

def through.if(mu: KM(), +b: Bool, +p: Way(), +m: U32, +k: U32, eu: {Ta.u32.unstep(b, m) == mu : KM()}, h: {Ta.Path.key.step(mu, kk => Ta.Path.key(p, kk)) == Some{k} : KM()}) -> Through(b, p, k):
  match mu:
    case None{}: K.none.some(U32, Through(b, p, k), k, h)
    case Some{+j}: through.some(b, p, m, j, k, h, stepped(b, m, j, eu))

def through(+b: Bool, +p: Way(), +m: U32, +k: U32, h: {Ta.Path.key(Con{b, p}, m) == Some{k} : KM()}) -> Through(b, p, k):
  through.if(Ta.u32.unstep(b, m), b, p, m, k, {==}, h)

def inj.if(mu: KM(), mv: KM(), +b: Bool, +p: Way(), +m: U32, +n: U32, +k: U32, eu: {Ta.u32.unstep(b, m) == mu : KM()}, ev: {Ta.u32.unstep(b, n) == mv : KM()},
  h: {Ta.Path.key.step(mu, kk => Ta.Path.key(p, kk)) == Some{k} : KM()}, g: {Ta.Path.key.step(mv, kk => Ta.Path.key(p, kk)) == Some{k} : KM()},
  go: @+i: U32 -> @+j: U32 -> {Ta.Path.key(p, i) == Some{k} : KM()} -> {Ta.Path.key(p, j) == Some{k} : KM()} -> {i == j : U32}) -> {m == n : U32}:
  match mu mv:
    case None{} _: K.none.some(U32, {m == n : U32}, k, h)
    case Some{+i} None{}: K.none.some(U32, {m == n : U32}, k, g)
    case Some{+i} Some{+j}:
      inj.some(b, m, n, i, j, go(i)(j)(h)(g), stepped(b, m, i, eu), stepped(b, n, j, ev))

# a way gives each number from one number only
def inj(p: Way(), +m: U32, +n: U32, +k: U32, h: {Ta.Path.key(p, m) == Some{k} : KM()}, g: {Ta.Path.key(p, n) == Some{k} : KM()}) -> {m == n : U32}:
  match p:
    case Nil{}: Equal.trans(U32, m, k, n, K.some.inj(U32, m, k, h), Equal.sym(U32, n, k, K.some.inj(U32, n, k, g)))
    case Con{+b, +r}: inj.if(Ta.u32.unstep(b, m), Ta.u32.unstep(b, n), b, r, m, n, k, {==}, {==}, h, g, +i => +j => a => c => inj(r, i, j, k, a, c))

def apart(+p: Way(), +k: U32, a: Through(False{}, p, k), b: Through(True{}, p, k)) -> Empty:
  match a b:
    case Tuple{+i, Tuple{h, Tuple{_, o}}} Tuple{+j, Tuple{g, Tuple{_, q}}}:
      K.ff(Empty, K.trans3(Bool, False{}, Tr.Key.is_odd(U32.sub(i, 1)), Tr.Key.is_odd(U32.sub(j, 1)), True{}, Equal.sym(Bool, Tr.Key.is_odd(U32.sub(i, 1)), False{}, o), Equal.cong(U32, Bool, z => Tr.Key.is_odd(U32.sub(z, 1)), i, j, inj(p, i, j, k, h, g)), q))

def below(+b: Bool, +p: Way(), +k: U32, h: {Ta.Path.key(p, 0) == Some{k} : KM()}, a: Through(b, p, k)) -> Empty:
  match a:
    case Tuple{+i, Tuple{g, Tuple{z, _}}}: K.ft(Empty, (%inj(p, i, 0, k, g, h) : {U32.is_zero(_) == False{} : Bool}; z))

# The keys of a tree
# ------------------

def hit.key(~V: Data, +t: Tr.Tree<Maybe<&2, V>>, +b: Bool, +p: Way(), +k: U32, +v: V, h: Ta.Hit(~V, t, Con{b, p}, k, v)) -> Through(b, p, k):
  (+m, r) = h
  match r:
    case Ta.Both{e, _}: through(b, p, m, k, e)

def entry.key(~V: Data, +t: Tr.Tree<Maybe<&2, V>>, +b: Bool, +p: Way(), +k: U32, h: Ks.More(V, Ta.Tab.entries(V, t, Con{b, p}), k)) -> Through(b, p, k):
  (+v, g) = h
  hit.key(~V, t, b, p, k, v, Ta.tab.entries.out.go(~V, t, Con{b, p}, k, v, g))

# an entry of a part of the tree comes through this part
def of(~V: Data, +t: Tr.Tree<Maybe<&2, V>>, +b: Bool, +p: Way(), +k: U32, h: {Ks.in_all(V, Ta.Tab.entries(V, t, Con{b, p}), k) == True{} : Bool}) -> Through(b, p, k):
  entry.key(~V, t, b, p, k, Ks.in.of(V, Ta.Tab.entries(V, t, Con{b, p}), k, h))

def no.two(a: Bool, b: Bool, +n: Nat, no: {a == True{} : Bool} -> {b == True{} : Bool} -> Empty) -> {Nat.add(bit(a), Nat.add(bit(b), n)) == Nat.add(bit(a || b), n) : Nat}:
  match a b:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}: Empty.absurd({2n+n == 1n+n : Nat}, no({==})({==}))

def or.two(-G: Type, a: Bool, b: Bool, h: {a || b == True{} : Bool}, l: {a == True{} : Bool} -> G, r: {b == True{} : Bool} -> G) -> G:
  match a:
    case True{}: l({==})
    case False{}: r(h)

def lo(-V: Data, l: Tr.Tree<Maybe<&2, V>>, +p: Way(), +k: U32) -> Bool:
  Ks.in_all(V, Ta.Tab.entries(V, l, Con{False{}, p}), k)

def hi(-V: Data, r: Tr.Tree<Maybe<&2, V>>, +p: Way(), +k: U32) -> Bool:
  Ks.in_all(V, Ta.Tab.entries(V, r, Con{True{}, p}), k)

def sides(~V: Data, +l: Tr.Tree<Maybe<&2, V>>, +r: Tr.Tree<Maybe<&2, V>>, +p: Way(), +acc: L.Us(), +k: U32,
  il: {count(Ks.go(~V, l, Con{False{}, p}, Ks.go(~V, r, Con{True{}, p}, acc)), k) == Nat.add(bit(lo(V, l, p, k)), count(Ks.go(~V, r, Con{True{}, p}, acc), k)) : Nat},
  ih: {count(Ks.go(~V, r, Con{True{}, p}, acc), k) == Nat.add(bit(hi(V, r, p, k)), count(acc, k)) : Nat}) ->
  {count(Ks.go(~V, l, Con{False{}, p}, Ks.go(~V, r, Con{True{}, p}, acc)), k) == Nat.add(bit(Ks.in_all(V, Ks.sides(V, l, r, p), k)), count(acc, k)) : Nat}:
  +a: Bool = lo(V, l, p, k)
  +b: Bool = hi(V, r, p, k)
  +n: Nat = count(acc, k)
  %Equal.sym(Bool, Ks.in_all(V, Ks.sides(V, l, r, p), k), a || b, Ks.in.append(V, Ta.Tab.entries(V, l, Con{False{}, p}), Ta.Tab.entries(V, r, Con{True{}, p}), k)) :
    {count(Ks.go(~V, l, Con{False{}, p}, Ks.go(~V, r, Con{True{}, p}, acc)), k) == Nat.add(bit(_), n) : Nat}
  K.trans3(Nat, count(Ks.go(~V, l, Con{False{}, p}, Ks.go(~V, r, Con{True{}, p}, acc)), k), Nat.add(bit(a), count(Ks.go(~V, r, Con{True{}, p}, acc), k)), Nat.add(bit(a), Nat.add(bit(b), n)), Nat.add(bit(a || b), n), il,
    Equal.cong(Nat, Nat, z => Nat.add(bit(a), z), count(Ks.go(~V, r, Con{True{}, p}, acc), k), Nat.add(bit(b), n), ih),
    no.two(a, b, n, x => y => apart(p, k, of(~V, l, False{}, p, k, x), of(~V, r, True{}, p, k, y))))

def sides.of(~V: Data, +l: Tr.Tree<Maybe<&2, V>>, +r: Tr.Tree<Maybe<&2, V>>, +p: Way(), +k: U32, +h: {Ta.Path.key(p, 0) == Some{k} : KM()}, g: {Ks.in_all(V, Ks.sides(V, l, r, p), k) == True{} : Bool}) -> Empty:
  or.two(Empty, lo(V, l, p, k), hi(V, r, p, k),
    (%Ks.in.append(V, Ta.Tab.entries(V, l, Con{False{}, p}), Ta.Tab.entries(V, r, Con{True{}, p}), k) : {_ == True{} : Bool}; g),
    x => below(False{}, p, k, h, of(~V, l, False{}, p, k, x)), y => below(True{}, p, k, h, of(~V, r, True{}, p, k, y)))

def node(~V: Data, x: Maybe<&2, V>, mk: KM(), +l: Tr.Tree<Maybe<&2, V>>, +r: Tr.Tree<Maybe<&2, V>>, +p: Way(), +acc: L.Us(), +k: U32, +em: {Ta.Path.key(p, 0) == mk : KM()}, low: Ks.Low(V, x, mk),
  h: {count(Ks.go(~V, l, Con{False{}, p}, Ks.go(~V, r, Con{True{}, p}, acc)), k) == Nat.add(bit(Ks.in_all(V, Ks.sides(V, l, r, p), k)), count(acc, k)) : Nat}) ->
  {count(Ks.go(~V, Tr.Tree.node{x, l, r}, p, acc), k) == Nat.add(bit(Ks.in_all(V, List.append(&2, Ta.Entry<V>, Ta.Maybe.entry(V, x, mk), Ks.sides(V, l, r, p)), k)), count(acc, k)) : Nat}:
  match x mk:
    case None{} _: h
    case Some{+v} None{}: K.ff({count(Ks.go(~V, Tr.Tree.node{Some{v}, l, r}, p, acc), k) == Nat.add(bit(Ks.in_all(V, Ks.sides(V, l, r, p), k)), count(acc, k)) : Nat}, low)
    case Some{+v} Some{+j}:
      +more: L.Us() = Ks.go(~V, l, Con{False{}, p}, Ks.go(~V, r, Con{True{}, p}, acc))
      +c: Bool = Ks.in_all(V, Ks.sides(V, l, r, p), k)
      %Equal.sym(U32, Ks.at(p), j, Ks.key.here(p, j, em)) : {Nat.add(bit(U32.is_eq(_, k)), count(more, k)) == Nat.add(bit(U32.is_eq(j, k) || c), count(acc, k)) : Nat}
      %Equal.sym(Nat, count(more, k), Nat.add(bit(c), count(acc, k)), h) : {Nat.add(bit(U32.is_eq(j, k)), _) == Nat.add(bit(U32.is_eq(j, k) || c), count(acc, k)) : Nat}
      no.two(U32.is_eq(j, k), c, count(acc, k), e => g => sides.of(~V, l, r, p, k, (%Q.eq.of(j, k, e) : {Ta.Path.key(p, 0) == Some{_} : KM()}; em), g))

def go(~V: Data, t: Tr.Tree<Maybe<&2, V>>, +p: Way(), +acc: L.Us(), +k: U32, f: Ks.Fit.at(V, t, p)) -> {count(Ks.go(~V, t, p, acc), k) == Nat.add(bit(Ks.in_all(V, Ta.Tab.entries(V, t, p), k)), count(acc, k)) : Nat}:
  match t f:
    case Tr.Tree.none{} _: {==}
    case Tr.Tree.node{+x, +l, +r} Tuple{low, Tuple{fl, fh}}:
      node(~V, x, Ta.Path.key(p, 0), l, r, p, acc, k, {==}, low, sides(~V, l, r, p, acc, k, go(~V, l, Con{False{}, p}, Ks.go(~V, r, Con{True{}, p}, acc), k, fl), go(~V, r, Con{True{}, p}, acc, k, fh)))

# From the count
# --------------

def in.if(b: Bool, +rest: L.Us(), +k: U32, h: {b || He.In(rest, k) == True{} : Bool}, go: {He.In(rest, k) == True{} : Bool} -> {Nat.is_lt(0n, count(rest, k)) == True{} : Bool}) -> {Nat.is_lt(0n, Nat.add(bit(b), count(rest, k))) == True{} : Bool}:
  match b:
    case True{}: K.le.lt(0n, 1n+count(rest, k), K.le.of_zero(count(rest, k)))
    case False{}: go(h)

def in.count(ks: L.Us(), +k: U32, h: {He.In(ks, k) == True{} : Bool}) -> {Nat.is_lt(0n, count(ks, k)) == True{} : Bool}:
  match ks:
    case Nil{}: K.ff({False{} == True{} : Bool}, h)
    case Con{+j, +rest}: in.if(U32.is_eq(j, k), rest, k, h, g => in.count(rest, k, g))

# the keys come once, or a number is there twice
def Twice(ks: L.Us()) -> Data:
  +ks = ks
  M.Ex(U32, k => {Nat.is_lt(1n, count(ks, k)) == True{} : Bool})

type Find<-A: Data, -B: Data> is Data:
  Find.once{h: A}
  Find.twice{h: B}

def more(+j: U32, +rest: L.Us(), h: Twice(rest)) -> Twice(Con{j, rest}):
  match h:
    case Tuple{+k, g}: Tuple{k, K.lt.le.lt(1n, count(rest, k), Nat.add(bit(U32.is_eq(j, k)), count(rest, k)), g, K.le.right(bit(U32.is_eq(j, k)), count(rest, k)))}

def here(b: Bool, +j: U32, +rest: L.Us(), e: {He.In(rest, j) == b : Bool}, o: He.Once(rest)) -> Find<He.Once(Con{j, rest}), Twice(Con{j, rest})>:
  match b:
    case False{}: Find.once{Tuple{e, o}}
    case True{}: Find.twice{Tuple{j, (%Equal.sym(Bool, U32.is_eq(j, j), True{}, Q.eq.same(j)) : {Nat.is_lt(1n, Nat.add(bit(_), count(rest, j))) == True{} : Bool}; in.count(rest, j, e))}}

def find.next(+j: U32, +rest: L.Us(), h: Find<He.Once(rest), Twice(rest)>) -> Find<He.Once(Con{j, rest}), Twice(Con{j, rest})>:
  match h:
    case Find.twice{g}: Find.twice{more(j, rest, g)}
    case Find.once{o}: here(He.In(rest, j), j, rest, {==}, o)

def find(ks: L.Us()) -> Find<He.Once(ks), Twice(ks)>:
  match ks:
    case Nil{}: Find.once{Unit{}}
    case Con{+j, +rest}: find.next(j, rest, find(rest))

def bit.one(b: Bool) -> {Nat.is_lt(1n, Nat.add(bit(b), 0n)) == False{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def from(~V: Data, +t: L.Dict(V), f: Ks.Fit(V, t), h: Find<He.Once(Tr.Tree.keys(~V, t)), Twice(Tr.Tree.keys(~V, t))>) -> He.Once(Tr.Tree.keys(~V, t)):
  match h:
    case Find.once{o}: o
    case Find.twice{Tuple{+k, g}}:
      +c: Bool = Ks.in_all(V, Ta.Tab.entries(V, t, Nil{}), k)
      K.ff(He.Once(Tr.Tree.keys(~V, t)), Equal.trans(Bool, False{}, Nat.is_lt(1n, Nat.add(bit(c), 0n)), True{}, Equal.sym(Bool, Nat.is_lt(1n, Nat.add(bit(c), 0n)), False{}, bit.one(c)),
        (%go(~V, t, Nil{}, Nil{}, k, f) : {Nat.is_lt(1n, _) == True{} : Bool}; g)))

# LEMMA
def once(~V: Data, +t: L.Dict(V), f: Ks.Fit(V, t)) -> He.Once(Tr.Tree.keys(~V, t)):
  from(~V, t, f, find(Tr.Tree.keys(~V, t)))

# LEMMA: all bodies can go at once
def all(+t: He.Rs(), f: Ks.Fit(H.Range, t)) -> He.Once(Tr.Tree.keys(~H.Range, t)):
  once(~H.Range, t, f)

def fit.of(+rs: He.Rs(), +a: L.Supply, y: N.Heap<T.Bytes()>, +t: C.Table, +m: M.Mem(), h: He.Same(N.Heap{a, rs}, y, t, m)) -> Ks.Fit(H.Range, rs):
  match y h:
    case N.Heap{_, _} He.Rel{_, _, _, _, fit}: fit

def Clear(x: N.Heap<H.Range>, +t: C.Table) -> Data:
  +rs: List<&2, H.Range> = To.Heap.all(x)
  K.P2(M.Ok(M.dropped(t, rs)), {C.Table.change(t, H.Change{Nil{}, rs}) == Some{C.Changed{M.dropped(t, rs), M.addrs(rs, C.Table.live(t), Nil{})}} : M.Mc()})

def ok.of(x: N.Heap<H.Range>, y: N.Heap<T.Bytes()>, -t: C.Table, -m: M.Mem(), h: He.Same(x, y, t, m)) -> M.Ok(t):
  match x y h:
    case N.Heap{_, _} N.Heap{_, _} He.Rel{_, _, _, ok, _}: ok

def cleared(+x: N.Heap<H.Range>, +y: N.Heap<T.Bytes()>, +t: C.Table, +m: M.Mem(), +ks: L.Us(),
  h: K.P2(He.Same(N.Heap.free(~H.Range, ks, x), N.Heap.free(~T.Bytes(), ks, y), M.dropped(t, He.drops(ks, x)), M.freed(He.drops(ks, x), t, m)),
    {C.Table.change(t, H.Change{Nil{}, He.drops(ks, x)}) == Some{C.Changed{M.dropped(t, He.drops(ks, x)), M.addrs(He.drops(ks, x), C.Table.live(t), Nil{})}} : M.Mc()})) ->
  K.P2(M.Ok(M.dropped(t, He.drops(ks, x))), {C.Table.change(t, H.Change{Nil{}, He.drops(ks, x)}) == Some{C.Changed{M.dropped(t, He.drops(ks, x)), M.addrs(He.drops(ks, x), C.Table.live(t), Nil{})}} : M.Mc()}):
  match h:
    case Tuple{same, e}: Tuple{ok.of(N.Heap.free(~H.Range, ks, x), N.Heap.free(~T.Bytes(), ks, y), M.dropped(t, He.drops(ks, x)), M.freed(He.drops(ks, x), t, m), same), e}

# LEMMA: all bodies go, and the storage stays right
def clear(x: N.Heap<H.Range>, +y: N.Heap<T.Bytes()>, +t: C.Table, +m: M.Mem(), +h: He.Same(x, y, t, m)) -> Clear(x, t):
  match x:
    case N.Heap{+a, +rs}:
      +ks: L.Us() = Tr.Tree.keys(~H.Range, rs)
      +z: N.Heap<H.Range> = N.Heap{a, rs}
      cleared(z, y, t, m, ks, He.free(z, y, t, m, ks, h, all(rs, fit.of(rs, a, y, t, m, h))))
