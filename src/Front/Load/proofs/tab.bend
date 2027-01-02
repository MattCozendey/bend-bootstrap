import Base
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/nat.bend as Na
import ../../../Shared/proofs/u32.bend as U
import ../../../Shared/proofs/path.bend as P
import ../../Term/impl.bend as T
import ../../../Shared/proofs/double.bend as Dou

# The table T.Tab
# ===============
#
# A T.Tab is the tree of ../../../Shared/proofs/path.bend, and the path of the number k is P.Path.of. Below the view:
# what a table gives after one set, and sets of two keys.

def M(-V: Data) -> Data:
  Maybe<&2, V>

def tree(-V: Data, t: T.Tab<V>) -> P.Tree<V>:
  match t:
    case T.Tip{}:
      P.Tip{}
    case T.Bin{v, l, r}:
      P.Bin{v, tree(V, l), tree(V, r)}

def back(-V: Data, t: P.Tree<V>) -> T.Tab<V>:
  match t:
    case P.Tip{}:
      T.Tip{}
    case P.Bin{v, l, r}:
      T.Bin{v, back(V, l), back(V, r)}

def back.tree(-V: Data, t: T.Tab<V>) -> {back(V, tree(V, t)) == t : T.Tab<V>}:
  match t:
    case T.Tip{}:
      {==}
    case T.Bin{+v, +l, +r}:
      %Equal.sym(T.Tab<V>, back(V, tree(V, l)), l, back.tree(V, l)) : {T.Bin{v, _, back(V, tree(V, r))} == t : T.Tab<V>}
      Equal.cong(T.Tab<V>, T.Tab<V>, z => T.Bin{v, l, z}, back(V, tree(V, r)), r, back.tree(V, r))

def tree.inj(-V: Data, +a: T.Tab<V>, +b: T.Tab<V>, h: {tree(V, a) == tree(V, b) : P.Tree<V>}) -> {a == b : T.Tab<V>}:
  %back.tree(V, a) : {_ == b : T.Tab<V>}
  %back.tree(V, b) : {back(V, tree(V, a)) == _ : T.Tab<V>}
  %h : {back(V, tree(V, a)) == back(V, _) : T.Tab<V>}
  {==}
# The view
# --------


def step(-P: Bool -> Bool -> U32 -> Type, +m: Nat, +h: K.Yes(N.fits(32n, 1n+m)), x: P(False{}, Q.odd(m), U32.from_nat(Q.half(m))))
  -> P(U32.is_zero(U32.from_nat(1n+m)), U32.is_eq(U32.and(U32.sub(U32.from_nat(1n+m), 1), 1), 1), U32.shr(U32.sub(U32.from_nat(1n+m), 1))):
  -t2 = U32.shr(U32.from_nat(m))
  -t1 = U32.and(U32.from_nat(m), 1)
  +g = N.fits.pred(32n, m, h)
  %Equal.sym(U32, U32.sub(U32.from_nat(1n+m), 1), U32.from_nat(m), U.succ.pred(m)) : P(U32.is_zero(U32.from_nat(1n+m)), U32.is_eq(U32.and(_, 1), 1), U32.shr(_))
  %Equal.sym(Bool, U32.is_zero(U32.from_nat(1n+m)), False{}, U.succ.zero(m, h)) : P(_, U32.is_eq(t1, 1), t2)
  %Equal.sym(Bool, U32.is_eq(t1, 1), Q.odd(m), (%Equal.sym(U32, t1, Bool.to_u32(U.Bit(U32.from_nat(m))), U.and.one(U32.from_nat(m))) : {U32.is_eq(_, 1) == Q.odd(m) : Bool}; %Equal.sym(U32, U32.from_nat(m), U32{N.from(32n, m)}, N.u32.from(m)) : {U32.is_eq(Bool.to_u32(U.Bit(_)), 1) == Q.odd(m) : Bool}; %Equal.sym(Word(32n), N.from(32n, m), WCon{Q.odd(m), N.from(31n, Q.half(m))}, Q.from.half(m, 31n)) : {U32.is_eq(Bool.to_u32(U.Bit(U32{_})), 1) == Q.odd(m) : Bool}; By.bool(Q.odd(m), b => {U32.is_eq(Bool.to_u32(b), 1) == b : Bool}, {==}, {==}))) : P(False{}, _, t2)
  %Equal.sym(U32, t2, U32.from_nat(Q.half(m)), U.shr.half(m, g)) : P(False{}, Q.odd(m), _)
  x

def half.fits(+m: Nat, h: K.Yes(N.fits(32n, 1n+m))) -> K.Yes(N.fits(32n, Q.half(m))):
  Q.half.fits(m, 31n, N.fits.pred(32n, m, h))

def get.is(-V: Data, t: T.Tab<V>, d: Nat, n: Nat, +h: K.Yes(N.fits(32n, n)), +w: K.Yes(P.whole(P.Path.of(d, n))))
  -> {T.Tab.get(V, t, U32.from_nat(n)) == P.get(V, P.Path.of(d, n), tree(V, t)) : M(V)}:
  match t d n:
    case T.Tip{} +d +n:
      Equal.sym(M(V), P.get(V, P.Path.of(d, n), P.Tip{}), None{}, P.get.tip(V, P.Path.of(d, n)))
    case T.Bin{+v, +l, +r} 0n +n:
      K.ff({T.Tab.get(V, T.Bin{v, l, r}, U32.from_nat(n)) == None{} : M(V)}, w)
    case T.Bin{_, _, _} 1n+_ 0n:
      {==}
    case T.Bin{+v, +l, +r} 1n++d 1n++m:
      step(z => o => s => {T.Tab.get.if(V, z, o, v, u => T.Tab.get(V, l, s), u => T.Tab.get(V, r, s)) == P.get(V, P.Path.of(d, Q.half(m)), P.side(V, Q.odd(m), P.Bin{v, tree(V, l), tree(V, r)})) : M(V)}, m, h,
        By.bool(Q.odd(m), b => {T.Tab.get.if(V, False{}, b, v, u => T.Tab.get(V, l, U32.from_nat(Q.half(m))), u => T.Tab.get(V, r, U32.from_nat(Q.half(m)))) == P.get(V, P.Path.of(d, Q.half(m)), P.side(V, b, P.Bin{v, tree(V, l), tree(V, r)})) : M(V)},
          get.is(V, r, d, Q.half(m), half.fits(m, h), w), get.is(V, l, d, Q.half(m), half.fits(m, h), w)))

def set.side(-V: Data, b: Bool, +d: Nat, +n: Nat, +v: M(V), +l: T.Tab<V>, +r: T.Tab<V>, +x: M(V),
  ih: @+t: T.Tab<V> -> {tree(V, T.Tab.set.go(V, d, t, U32.from_nat(n), x)) == P.set(V, P.Path.of(d, n), tree(V, t), x) : P.Tree<V>})
  -> {tree(V, T.Tab.set.if(V, False{}, b, u => T.Bin{x, l, r}, u => T.Bin{v, T.Tab.set.go(V, d, l, U32.from_nat(n), x), r}, u => T.Bin{v, l, T.Tab.set.go(V, d, r, U32.from_nat(n), x)})) ==
      P.set(V, P.Go{b, P.Path.of(d, n)}, tree(V, T.Bin{v, l, r}), x) : P.Tree<V>}:
  match b:
    case True{}:
      %ih(r) : {P.Bin{v, tree(V, l), tree(V, T.Tab.set.go(V, d, r, U32.from_nat(n), x))} == P.Bin{v, tree(V, l), _} : P.Tree<V>}
      {==}
    case False{}:
      %ih(l) : {P.Bin{v, tree(V, T.Tab.set.go(V, d, l, U32.from_nat(n), x)), tree(V, r)} == P.Bin{v, _, tree(V, r)} : P.Tree<V>}
      {==}

def set.bin(-V: Data, +d: Nat, +m: Nat, +v: M(V), +l: T.Tab<V>, +r: T.Tab<V>, +x: M(V), +h: K.Yes(N.fits(32n, 1n+m)),
  ih: @+t: T.Tab<V> -> {tree(V, T.Tab.set.go(V, d, t, U32.from_nat(Q.half(m)), x)) == P.set(V, P.Path.of(d, Q.half(m)), tree(V, t), x) : P.Tree<V>})
  -> {tree(V, T.Tab.set.go(V, 1n+d, T.Bin{v, l, r}, U32.from_nat(1n+m), x)) == P.set(V, P.Path.of(1n+d, 1n+m), tree(V, T.Bin{v, l, r}), x) : P.Tree<V>}:
  step(z => o => s => {tree(V, T.Tab.set.if(V, z, o, u => T.Bin{x, l, r}, u => T.Bin{v, T.Tab.set.go(V, d, l, s, x), r}, u => T.Bin{v, l, T.Tab.set.go(V, d, r, s, x)})) ==
      P.set(V, P.Path.of(1n+d, 1n+m), tree(V, T.Bin{v, l, r}), x) : P.Tree<V>}, m, h, set.side(V, Q.odd(m), d, Q.half(m), v, l, r, x, ih))

def set.is(-V: Data, d: Nat, n: Nat, t: T.Tab<V>, +x: M(V), +h: K.Yes(N.fits(32n, n)))
  -> {tree(V, T.Tab.set.go(V, d, t, U32.from_nat(n), x)) == P.set(V, P.Path.of(d, n), tree(V, t), x) : P.Tree<V>}:
  match d n t:
    case 0n _ _:
      {==}
    case 1n+_ 0n T.Tip{}:
      {==}
    case 1n+_ 0n T.Bin{_, _, _}:
      {==}
    case 1n++d 1n++m T.Tip{}:
      %By.bool(Q.odd(m), b => {P.set(V, P.Go{b, P.Path.of(d, Q.half(m))}, P.Bin{None{}, P.Tip{}, P.Tip{}}, x) == P.set(V, P.Go{b, P.Path.of(d, Q.half(m))}, P.Tip{}, x) : P.Tree<V>}, {==}, {==}) :
        {tree(V, T.Tab.set.go(V, 1n+d, T.Tip{}, U32.from_nat(1n+m), x)) == _ : P.Tree<V>}
      set.bin(V, d, m, None{}, T.Tip{}, T.Tip{}, x, h, t => set.is(V, d, Q.half(m), t, x, half.fits(m, h)))
    case 1n++d 1n++m T.Bin{+v, +l, +r}:
      set.bin(V, d, m, v, l, r, x, h, t => set.is(V, d, Q.half(m), t, x, half.fits(m, h)))

# The laws
# --------

def Key(k: U32) -> P.Path:
  P.Path.of(34n, U32.to_nat(k))

def Put(-V: Data, t: T.Tab<V>, +k: U32, +x: M(V)) -> T.Tab<V>:
  T.Tab.set.go(V, 34n, t, k, x)

def key.same(+j: U32, +k: U32) -> {P.same(Key(j), Key(k)) == U32.is_eq(j, k) : Bool}:
  %Equal.sym(Bool, U32.is_eq(j, k), Nat.is_eq(U32.to_nat(j), U32.to_nat(k)), Na.eq.to(j, k)) : {P.same(Key(j), Key(k)) == _ : Bool}
  P.same.of(33n, U32.to_nat(j), U32.to_nat(k), N.fits.more(32n, 1n, U32.to_nat(j), Dou.fits.u32(j)), N.fits.more(32n, 1n, U32.to_nat(k), Dou.fits.u32(k)))

def get.key(-V: Data, +t: T.Tab<V>, +k: U32) -> {T.Tab.get(V, t, k) == P.get(V, Key(k), tree(V, t)) : M(V)}:
  %U.back(k) : {T.Tab.get(V, t, _) == P.get(V, Key(k), tree(V, t)) : M(V)}
  get.is(V, t, 34n, U32.to_nat(k), Dou.fits.u32(k), P.whole.of(33n, U32.to_nat(k), N.fits.more(32n, 1n, U32.to_nat(k), Dou.fits.u32(k))))

def set.key(-V: Data, +t: T.Tab<V>, +k: U32, +x: M(V)) -> {tree(V, Put(V, t, k, x)) == P.set(V, Key(k), tree(V, t), x) : P.Tree<V>}:
  %U.back(k) : {tree(V, Put(V, t, _, x)) == P.set(V, Key(k), tree(V, t), x) : P.Tree<V>}
  set.is(V, 34n, U32.to_nat(k), t, x, Dou.fits.u32(k))

# what is at k after a set of j
def get.set(-V: Data, +t: T.Tab<V>, +j: U32, +k: U32, +x: M(V)) -> {T.Tab.get(V, Put(V, t, j, x), k) == Bool.pick(M(V), U32.is_eq(j, k), x, T.Tab.get(V, t, k)) : M(V)}:
  -t1 = P.get(V, Key(k), tree(V, t))
  %Equal.sym(M(V), T.Tab.get(V, t, k), t1, get.key(V, t, k)) : {T.Tab.get(V, Put(V, t, j, x), k) == Bool.pick(M(V), U32.is_eq(j, k), x, _) : M(V)}
  %Equal.sym(M(V), T.Tab.get(V, Put(V, t, j, x), k), P.get(V, Key(k), tree(V, Put(V, t, j, x))), get.key(V, Put(V, t, j, x), k)) : {_ == Bool.pick(M(V), U32.is_eq(j, k), x, t1) : M(V)}
  %Equal.sym(P.Tree<V>, tree(V, Put(V, t, j, x)), P.set(V, Key(j), tree(V, t), x), set.key(V, t, j, x)) : {P.get(V, Key(k), _) == Bool.pick(M(V), U32.is_eq(j, k), x, t1) : M(V)}
  %key.same(j, k) : {P.get(V, Key(k), P.set(V, Key(j), tree(V, t), x)) == Bool.pick(M(V), _, x, t1) : M(V)}
  P.get.set(V, Key(j), Key(k), tree(V, t), x)

def set.two(-V: Data, +t: T.Tab<V>, +j: U32, +k: U32, +x: M(V), +y: M(V)) -> {tree(V, Put(V, Put(V, t, j, x), k, y)) == P.set(V, Key(k), P.set(V, Key(j), tree(V, t), x), y) : P.Tree<V>}:
  %set.key(V, t, j, x) : {tree(V, Put(V, Put(V, t, j, x), k, y)) == P.set(V, Key(k), _, y) : P.Tree<V>}
  set.key(V, Put(V, t, j, x), k, y)

def set.set(-V: Data, +t: T.Tab<V>, +k: U32, +x: M(V), +y: M(V)) -> {Put(V, Put(V, t, k, x), k, y) == Put(V, t, k, y) : T.Tab<V>}:
  -t1 = P.set(V, Key(k), P.set(V, Key(k), tree(V, t), x), y)
  tree.inj(V, Put(V, Put(V, t, k, x), k, y), Put(V, t, k, y),
    Equal.trans(P.Tree<V>, tree(V, Put(V, Put(V, t, k, x), k, y)), t1, tree(V, Put(V, t, k, y)), set.two(V, t, k, k, x, y),
      (%Equal.sym(P.Tree<V>, tree(V, Put(V, t, k, y)), P.set(V, Key(k), tree(V, t), y), set.key(V, t, k, y)) : {t1 == _ : P.Tree<V>}; P.set.set(V, Key(k), tree(V, t), x, y))))
