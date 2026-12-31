# The keys of a tree are the numbers that have something in it
# ============================================================
#
# Tree.keys adds up a number on its way down. That is right as long as nothing lies deeper than a number of 32 bits can say. A tree that was made by
# add and del is so, and this is Fit.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/bools.bend as Bs
import ../../../../Shared/proofs/order_inc.bend as Oi
import ../../../../Shared/proofs/tree_all.bend as Ta
import ../../../../Shared/proofs/u32_group.bend as G
import ../../link.bend as L
import ./inv.bend as I

def Way() -> Data:
  List<&2, Bool>

# the numbers that the walk has after this way, its last step first
def by(p: Way()) -> U32:
  match p:
    case Nil{}:
      1
    case Con{_, r}:
      +b = by(r)
      U32.add(b, b)

def at(p: Way()) -> U32:
  match p:
    case Nil{}:
      0
    case Con{False{}, +r}:
      U32.add(at(r), by(r))
    case Con{True{}, +r}:
      +b = by(r)
      U32.add(at(r), U32.add(b, b))

# What a step up does
# -------------------

def to.pad(w: Nat, x: Word(w)) -> {N.to(1n+w, Word.shr.pad(w, x)) == N.to(w, x) : Nat}:
  match w x:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+b, +t}:
      %Equal.sym(Nat, N.to(2n+p, WCon{b, Word.shr.pad(p, t)}), Q.bit(b, N.to(1n+p, Word.shr.pad(p, t))), Q.to.bit(1n+p, b, Word.shr.pad(p, t))) : {_ == N.to(1n+p, WCon{b, t}) : Nat}
      %Equal.sym(Nat, N.to(1n+p, WCon{b, t}), Q.bit(b, N.to(p, t)), Q.to.bit(p, b, t)) : {Q.bit(b, N.to(1n+p, Word.shr.pad(p, t))) == _ : Nat}
      Equal.cong(Nat, Nat, n => Q.bit(b, n), N.to(1n+p, Word.shr.pad(p, t)), N.to(p, t), to.pad(p, t))

# the number of the word whose bits are these
def up(b: Bool, n: Nat) -> Nat:
  1n+Q.bit(b, n)

def unstep.if(c: Bool, +b: Bool, +x: Word(Nu.n32()), +k: U32,
  +ec: {Bool.and(Bool.not(Ta.word.msb(Nu.n31(), x)), Bool.not(N.full(Nu.n32(), WCon{b, Ta.word.init(Nu.n31(), x)}))) == c : Bool},
  hs: {Bool.pick(Maybe<&2, U32>, c, Some{U32{Word.inc(Nu.n32(), WCon{b, Ta.word.init(Nu.n31(), x)})}}, None{}) == Some{k} : Maybe<&2, U32>}) ->
  {U32.to_nat(k) == up(b, U32.to_nat(U32{x})) : Nat}:
  match c:
    case False{}:
      K.none.some(U32, {U32.to_nat(k) == up(b, U32.to_nat(U32{x})) : Nat}, k, hs)
    case True{}:
      +i = {Ta.word.init(Nu.n31(), x) : Word(Nu.n31())}
      +ek = K.some.inj(U32, U32{Word.inc(Nu.n32(), WCon{b, i})}, k, hs)
      +hm = K.not.t(Ta.word.msb(Nu.n31(), x), K.and.l(Bool.not(Ta.word.msb(Nu.n31(), x)), Bool.not(N.full(Nu.n32(), WCon{b, i})), ec))
      +hf = K.not.t(N.full(Nu.n32(), WCon{b, i}), K.and.r(Bool.not(Ta.word.msb(Nu.n31(), x)), Bool.not(N.full(Nu.n32(), WCon{b, i})), ec))
      %ek : {U32.to_nat(_) == up(b, U32.to_nat(U32{x})) : Nat}
      %Ta.word.pad_init(Nu.n31(), x, hm) : {N.to(Nu.n32(), Word.inc(Nu.n32(), WCon{b, i})) == up(b, N.to(Nu.n32(), _)) : Nat}
      %Equal.sym(Nat, N.to(Nu.n32(), Word.shr.pad(Nu.n31(), i)), N.to(Nu.n31(), i), to.pad(Nu.n31(), i)) : {N.to(Nu.n32(), Word.inc(Nu.n32(), WCon{b, i})) == up(b, _) : Nat}
      %Equal.sym(Nat, N.to(Nu.n32(), Word.inc(Nu.n32(), WCon{b, i})), N.bump(N.full(Nu.n32(), WCon{b, i}), N.to(Nu.n32(), WCon{b, i})), N.inc.nat(Nu.n32(), WCon{b, i})) : {_ == up(b, N.to(Nu.n31(), i)) : Nat}
      %Equal.sym(Bool, N.full(Nu.n32(), WCon{b, i}), False{}, hf) : {N.bump(_, N.to(Nu.n32(), WCon{b, i})) == up(b, N.to(Nu.n31(), i)) : Nat}
      Equal.cong(Nat, Nat, n => 1n+n, N.to(Nu.n32(), WCon{b, i}), Q.bit(b, N.to(Nu.n31(), i)), Q.to.bit(Nu.n31(), b, i))

def unstep(+b: Bool, m: U32, +k: U32, hs: {Ta.u32.unstep(b, m) == Some{k} : Maybe<&2, U32>}) -> {U32.to_nat(k) == up(b, U32.to_nat(m)) : Nat}:
  match m:
    case U32{+x}:
      unstep.if(Bool.and(Bool.not(Ta.word.msb(Nu.n31(), x)), Bool.not(N.full(Nu.n32(), WCon{b, Ta.word.init(Nu.n31(), x)}))), b, x, k, {==}, hs)

def twice(n: Nat, +x: U32) -> {G.Mul(Nat.double(n), x) == G.Mul(n, U32.add(x, x)) : U32}:
  match n:
    case 0n:
      {==}
    case 1n++m:
      %twice(m, x) : {U32.add(x, U32.add(x, G.Mul(Nat.double(m), x))) == U32.add(U32.add(x, x), _) : U32}
      Equal.sym(U32, U32.add(U32.add(x, x), G.Mul(Nat.double(m), x)), U32.add(x, U32.add(x, G.Mul(Nat.double(m), x))), G.assoc(x, x, G.Mul(Nat.double(m), x)))

def step.sum(b: Bool, +n: Nat, +p: Way()) -> {U32.add(at(p), G.Mul(up(b, n), by(p))) == U32.add(at(Con{b, p}), G.Mul(n, by(Con{b, p}))) : U32}:
  match b:
    case False{}:
      +a = {at(p) : U32}
      +s = {by(p) : U32}
      %twice(n, s) : {U32.add(a, U32.add(s, G.Mul(Nat.double(n), s))) == U32.add(U32.add(a, s), _) : U32}
      Equal.sym(U32, U32.add(U32.add(a, s), G.Mul(Nat.double(n), s)), U32.add(a, U32.add(s, G.Mul(Nat.double(n), s))), G.assoc(a, s, G.Mul(Nat.double(n), s)))
    case True{}:
      +a = {at(p) : U32}
      +s = {by(p) : U32}
      +m = {G.Mul(Nat.double(n), s) : U32}
      %twice(n, s) : {U32.add(a, U32.add(s, U32.add(s, m))) == U32.add(U32.add(a, U32.add(s, s)), _) : U32}
      %G.assoc(s, s, m) : {U32.add(a, _) == U32.add(U32.add(a, U32.add(s, s)), m) : U32}
      Equal.sym(U32, U32.add(U32.add(a, U32.add(s, s)), m), U32.add(a, U32.add(U32.add(s, s), m)), G.assoc(a, U32.add(s, s), m))

def mul.one(n: Nat) -> {G.Mul(n, 1) == U32.from_nat(n) : U32}:
  match n:
    case 0n:
      {==}
    case 1n++m:
      %Equal.sym(U32, G.Mul(m, 1), U32.from_nat(m), mul.one(m)) : {U32.add(1, _) == U32.inc(U32.from_nat(m)) : U32}
      %Oi.u32.inc_eq(U32.from_nat(m)) : {U32.add(1, U32.from_nat(m)) == _ : U32}
      G.comm(1, U32.from_nat(m))

def key.step(mu: Maybe<&2, U32>, +b: Bool, +r: Way(), +m: U32, +k: U32, eu: {Ta.u32.unstep(b, m) == mu : Maybe<&2, U32>},
  h: {Ta.Path.key.step(mu, kk => Ta.Path.key(r, kk)) == Some{k} : Maybe<&2, U32>},
  ih: @+j: U32 -> {Ta.Path.key(r, j) == Some{k} : Maybe<&2, U32>} -> {U32.add(at(r), G.Mul(U32.to_nat(j), by(r))) == k : U32}) ->
  {U32.add(at(Con{b, r}), G.Mul(U32.to_nat(m), by(Con{b, r}))) == k : U32}:
  match mu:
    case None{}:
      K.none.some(U32, {U32.add(at(Con{b, r}), G.Mul(U32.to_nat(m), by(Con{b, r}))) == k : U32}, k, h)
    case Some{+j}:
      %step.sum(b, U32.to_nat(m), r) : {_ == k : U32}
      %unstep(b, m, j, eu) : {U32.add(at(r), G.Mul(_, by(r))) == k : U32}
      ih(j, h)

# the number that lies at m after the way p
def key.at(p: Way(), +m: U32, +k: U32, h: {Ta.Path.key(p, m) == Some{k} : Maybe<&2, U32>}) -> {U32.add(at(p), G.Mul(U32.to_nat(m), by(p))) == k : U32}:
  match p:
    case Nil{}:
      %K.some.inj(U32, m, k, h) : {U32.add(0, G.Mul(U32.to_nat(m), 1)) == _ : U32}
      %Equal.sym(U32, G.Mul(U32.to_nat(m), 1), U32.from_nat(U32.to_nat(m)), mul.one(U32.to_nat(m))) : {U32.add(0, _) == m : U32}
      %Equal.sym(U32, U32.from_nat(U32.to_nat(m)), m, Na.from.to(m)) : {U32.add(0, _) == m : U32}
      G.zero.l(m)
    case Con{+b, +r}:
      key.step(Ta.u32.unstep(b, m), b, r, m, k, {==}, h, +j => g => key.at(r, j, k, g))

def key.here(+p: Way(), +k: U32, h: {Ta.Path.key(p, 0) == Some{k} : Maybe<&2, U32>}) -> {at(p) == k : U32}:
  Equal.trans(U32, at(p), U32.add(at(p), 0), k, Equal.sym(U32, U32.add(at(p), 0), at(p), G.zero(at(p))), key.at(p, 0, k, h))

# Nothing lies too deep
# ---------------------

def Low(-V: Data, x: Maybe<&2, V>, -k: Maybe<&2, U32>) -> Data:
  match x:
    case Some{_}:
      {Maybe.is_some(&2, U32, k) == True{} : Bool}
    case None{}:
      Unit

def Fit.at(-V: Data, t: Tr.Tree<Maybe<&2, V>>, +p: Way()) -> Data:
  match t:
    case Tr.Tree.none{}:
      Unit
    case Tr.Tree.node{x, lo, hi}:
      K.P2(Low(V, x, Ta.Path.key(p, 0)), K.P2(Fit.at(V, lo, Con{False{}, p}), Fit.at(V, hi, Con{True{}, p})))

def Fit(-V: Data, t: L.Dict(V)) -> Data:
  Fit.at(V, t, Nil{})

def fit.join(-V: Data, x: Maybe<&2, V>, lo: Tr.Tree<Maybe<&2, V>>, hi: Tr.Tree<Maybe<&2, V>>, +p: Way(), h: Fit.at(V, Tr.Tree.node{x, lo, hi}, p)) -> Fit.at(V, Tr.Tree.join(V, x, lo, hi), p):
  match x lo hi:
    case None{} Tr.Tree.none{} Tr.Tree.none{}:
      Unit{}
    case None{} Tr.Tree.none{} Tr.Tree.node{_, _, _}:
      h
    case None{} Tr.Tree.node{_, _, _} _:
      h
    case Some{_} _ _:
      h

def fit.del.if(~V: Data, z: Bool, o: Bool, +x: Maybe<&2, V>, +lo: Tr.Tree<Maybe<&2, V>>, +hi: Tr.Tree<Maybe<&2, V>>, +p: Way(), +s: U32, h: Fit.at(V, Tr.Tree.node{x, lo, hi}, p),
  il: Fit.at(V, lo, Con{False{}, p}) -> Fit.at(V, Tr.Tree.del(~V, lo, s), Con{False{}, p}),
  ih: Fit.at(V, hi, Con{True{}, p}) -> Fit.at(V, Tr.Tree.del(~V, hi, s), Con{True{}, p})) ->
  Fit.at(V, Tr.Tree.if(Tr.Tree<Maybe<&2, V>>, z, o, u => Tr.Tree.join(V, None{}, lo, hi), u => Tr.Tree.join(V, x, Tr.Tree.del(~V, lo, s), hi), u => Tr.Tree.join(V, x, lo, Tr.Tree.del(~V, hi, s))), p):
  match z o h:
    case True{} _ Tuple{_, r}:
      fit.join(V, None{}, lo, hi, p, Tuple{Unit{}, r})
    case False{} False{} Tuple{a, Tuple{l, r}}:
      fit.join(V, x, Tr.Tree.del(~V, lo, s), hi, p, Tuple{a, Tuple{il(l), r}})
    case False{} True{} Tuple{a, Tuple{l, r}}:
      fit.join(V, x, lo, Tr.Tree.del(~V, hi, s), p, Tuple{a, Tuple{l, ih(r)}})

def fit.del.at(~V: Data, t: Tr.Tree<Maybe<&2, V>>, +k: U32, +p: Way(), h: Fit.at(V, t, p)) -> Fit.at(V, Tr.Tree.del(~V, t, k), p):
  match t:
    case Tr.Tree.none{}:
      Unit{}
    case Tr.Tree.node{+x, +lo, +hi}:
      +s = {U32.shr(U32.sub(k, 1)) : U32}
      fit.del.if(~V, U32.is_zero(k), Tr.Key.is_odd(U32.sub(k, 1)), x, lo, hi, p, s, h, g => fit.del.at(~V, lo, s, Con{False{}, p}, g), g => fit.del.at(~V, hi, s, Con{True{}, p}, g))

# what lies at k after the way p is a number of 32 bits
def Is(p: Way(), k: U32) -> Data:
  {Maybe.is_some(&2, U32, Ta.Path.key(p, k)) == True{} : Bool}

def is.step(+b: Bool, +p: Way(), +k: U32, z: {U32.is_zero(k) == False{} : Bool}, o: {Tr.Key.is_odd(U32.sub(k, 1)) == b : Bool}, h: Is(p, k)) -> Is(Con{b, p}, U32.shr(U32.sub(k, 1))):
  %o : Is(Con{_, p}, U32.shr(U32.sub(k, 1)))
  %Equal.sym(Maybe<&2, U32>, Ta.u32.unstep(Tr.Key.is_odd(U32.sub(k, 1)), U32.shr(U32.sub(k, 1))), Some{k}, Ta.step.unstep(k, z)) :
    {Maybe.is_some(&2, U32, Ta.Path.key.step(_, kk => Ta.Path.key(p, kk))) == True{} : Bool}
  h

def Put(~V: Data, n: Nat, t: Tr.Tree<Maybe<&2, V>>, k: U32, x: V) -> Tr.Tree<Maybe<&2, V>>:
  Tr.Tree.put(~Maybe<&2, V>, ~None{}, n, t, k, Some{x})

def fit.none.if(~V: Data, z: Bool, o: Bool, +m: Nat, +k: U32, +x: V, +p: Way(), +ez: {U32.is_zero(k) == z : Bool}, eo: {Tr.Key.is_odd(U32.sub(k, 1)) == o : Bool}, h: Is(p, k),
  il: Is(Con{False{}, p}, U32.shr(U32.sub(k, 1))) -> Fit.at(V, Put(~V, m, Tr.Tree.none{}, U32.shr(U32.sub(k, 1)), x), Con{False{}, p}),
  ih: Is(Con{True{}, p}, U32.shr(U32.sub(k, 1))) -> Fit.at(V, Put(~V, m, Tr.Tree.none{}, U32.shr(U32.sub(k, 1)), x), Con{True{}, p})) ->
  Fit.at(V, Tr.Tree.if(Tr.Tree<Maybe<&2, V>>, z, o, u => Tr.Tree.node{Some{x}, Tr.Tree.none{}, Tr.Tree.none{}},
    u => Tr.Tree.node{None{}, Put(~V, m, Tr.Tree.none{}, U32.shr(U32.sub(k, 1)), x), Tr.Tree.none{}}, u => Tr.Tree.node{None{}, Tr.Tree.none{}, Put(~V, m, Tr.Tree.none{}, U32.shr(U32.sub(k, 1)), x)}), p):
  match z o:
    case True{} _:
      Tuple{(%Q.eq.of(k, 0, ez) : Is(p, _); h), Tuple{Unit{}, Unit{}}}
    case False{} False{}:
      Tuple{Unit{}, Tuple{il(is.step(False{}, p, k, ez, eo, h)), Unit{}}}
    case False{} True{}:
      Tuple{Unit{}, Tuple{Unit{}, ih(is.step(True{}, p, k, ez, eo, h))}}

def fit.node.if(~V: Data, z: Bool, o: Bool, +m: Nat, +k: U32, +x: V, +p: Way(), +y: Maybe<&2, V>, +lo: Tr.Tree<Maybe<&2, V>>, +hi: Tr.Tree<Maybe<&2, V>>,
  +ez: {U32.is_zero(k) == z : Bool}, eo: {Tr.Key.is_odd(U32.sub(k, 1)) == o : Bool}, h: Is(p, k), f: Fit.at(V, Tr.Tree.node{y, lo, hi}, p),
  il: Is(Con{False{}, p}, U32.shr(U32.sub(k, 1))) -> Fit.at(V, lo, Con{False{}, p}) -> Fit.at(V, Put(~V, m, lo, U32.shr(U32.sub(k, 1)), x), Con{False{}, p}),
  ih: Is(Con{True{}, p}, U32.shr(U32.sub(k, 1))) -> Fit.at(V, hi, Con{True{}, p}) -> Fit.at(V, Put(~V, m, hi, U32.shr(U32.sub(k, 1)), x), Con{True{}, p})) ->
  Fit.at(V, Tr.Tree.if(Tr.Tree<Maybe<&2, V>>, z, o, u => Tr.Tree.node{Some{x}, lo, hi},
    u => Tr.Tree.node{y, Put(~V, m, lo, U32.shr(U32.sub(k, 1)), x), hi}, u => Tr.Tree.node{y, lo, Put(~V, m, hi, U32.shr(U32.sub(k, 1)), x)}), p):
  match z o f:
    case True{} _ Tuple{_, r}:
      Tuple{(%Q.eq.of(k, 0, ez) : Is(p, _); h), r}
    case False{} False{} Tuple{a, Tuple{l, r}}:
      Tuple{a, Tuple{il(is.step(False{}, p, k, ez, eo, h), l), r}}
    case False{} True{} Tuple{a, Tuple{l, r}}:
      Tuple{a, Tuple{l, ih(is.step(True{}, p, k, ez, eo, h), r)}}

def fit.put(~V: Data, n: Nat, t: Tr.Tree<Maybe<&2, V>>, +k: U32, +x: V, +p: Way(), h: Is(p, k), f: Fit.at(V, t, p)) -> Fit.at(V, Put(~V, n, t, k, x), p):
  match n t:
    case 0n _:
      f
    case 1n++m Tr.Tree.none{}:
      +s = {U32.shr(U32.sub(k, 1)) : U32}
      fit.none.if(~V, U32.is_zero(k), Tr.Key.is_odd(U32.sub(k, 1)), m, k, x, p, {==}, {==}, h, g => fit.put(~V, m, Tr.Tree.none{}, s, x, Con{False{}, p}, g, Unit{}), g => fit.put(~V, m, Tr.Tree.none{}, s, x, Con{True{}, p}, g, Unit{}))
    case 1n++m Tr.Tree.node{+y, +lo, +hi}:
      +s = {U32.shr(U32.sub(k, 1)) : U32}
      fit.node.if(~V, U32.is_zero(k), Tr.Key.is_odd(U32.sub(k, 1)), m, k, x, p, y, lo, hi, {==}, {==}, h, f, g => e => fit.put(~V, m, lo, s, x, Con{False{}, p}, g, e), g => e => fit.put(~V, m, hi, s, x, Con{True{}, p}, g, e))

def fit.add(~V: Data, +t: L.Dict(V), +k: U32, +x: V, f: Fit(V, t)) -> Fit(V, Tr.Tree.add(~V, t, k, x)):
  fit.put(~V, Nu.n33(), t, k, x, Nil{}, {==}, f)

def fit.del(~V: Data, +t: L.Dict(V), +k: U32, f: Fit(V, t)) -> Fit(V, Tr.Tree.del(~V, t, k)):
  fit.del.at(~V, t, k, Nil{}, f)

# The keys
# --------

def in_all(-V: Data, es: List<&2, Ta.Entry<V>>, +k: U32) -> Bool:
  match es:
    case Nil{}:
      False{}
    case Con{Ta.Entry{j, _}, rest}:
      U32.is_eq(j, k) || in_all(V, rest, k)

def in.append(-V: Data, xs: List<&2, Ta.Entry<V>>, +ys: List<&2, Ta.Entry<V>>, +k: U32) -> {in_all(V, List.append(&2, Ta.Entry<V>, xs, ys), k) == in_all(V, xs, k) || in_all(V, ys, k) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{Ta.Entry{+j, +v}, +r}:
      %Equal.sym(Bool, in_all(V, List.append(&2, Ta.Entry<V>, r, ys), k), in_all(V, r, k) || in_all(V, ys, k), in.append(V, r, ys, k)) : {U32.is_eq(j, k) || _ == (U32.is_eq(j, k) || in_all(V, r, k)) || in_all(V, ys, k) : Bool}
      Equal.sym(Bool, (U32.is_eq(j, k) || in_all(V, r, k)) || in_all(V, ys, k), U32.is_eq(j, k) || (in_all(V, r, k) || in_all(V, ys, k)), Bs.or.assoc(U32.is_eq(j, k), in_all(V, r, k), in_all(V, ys, k)))

def sides(-V: Data, +lo: Tr.Tree<Maybe<&2, V>>, +hi: Tr.Tree<Maybe<&2, V>>, +p: Way()) -> List<&2, Ta.Entry<V>>:
  List.append(&2, Ta.Entry<V>, Ta.Tab.entries(V, lo, Con{False{}, p}), Ta.Tab.entries(V, hi, Con{True{}, p}))

def go(~V: Data, t: Tr.Tree<Maybe<&2, V>>, +p: Way(), acc: L.Us()) -> L.Us():
  Tr.Tree.keys.go(~V, t, at(p), by(p), acc)

def keys.sides(~V: Data, +lo: Tr.Tree<Maybe<&2, V>>, +hi: Tr.Tree<Maybe<&2, V>>, +p: Way(), +acc: L.Us(), +k: U32,
  il: @+a: L.Us() -> {I.has(go(~V, lo, Con{False{}, p}, a), k) == in_all(V, Ta.Tab.entries(V, lo, Con{False{}, p}), k) || I.has(a, k) : Bool},
  ih: @+a: L.Us() -> {I.has(go(~V, hi, Con{True{}, p}, a), k) == in_all(V, Ta.Tab.entries(V, hi, Con{True{}, p}), k) || I.has(a, k) : Bool}) ->
  {I.has(go(~V, lo, Con{False{}, p}, go(~V, hi, Con{True{}, p}, acc)), k) == in_all(V, sides(V, lo, hi, p), k) || I.has(acc, k) : Bool}:
  +xs = {Ta.Tab.entries(V, lo, Con{False{}, p}) : List<&2, Ta.Entry<V>>}
  +ys = {Ta.Tab.entries(V, hi, Con{True{}, p}) : List<&2, Ta.Entry<V>>}
  +r = {go(~V, hi, Con{True{}, p}, acc) : L.Us()}
  %Equal.sym(Bool, in_all(V, List.append(&2, Ta.Entry<V>, xs, ys), k), in_all(V, xs, k) || in_all(V, ys, k), in.append(V, xs, ys, k)) : {I.has(go(~V, lo, Con{False{}, p}, r), k) == _ || I.has(acc, k) : Bool}
  %Equal.sym(Bool, (in_all(V, xs, k) || in_all(V, ys, k)) || I.has(acc, k), in_all(V, xs, k) || (in_all(V, ys, k) || I.has(acc, k)), Bs.or.assoc(in_all(V, xs, k), in_all(V, ys, k), I.has(acc, k))) : {I.has(go(~V, lo, Con{False{}, p}, r), k) == _ : Bool}
  %ih(acc) : {I.has(go(~V, lo, Con{False{}, p}, r), k) == in_all(V, xs, k) || _ : Bool}
  il(r)

def keys.some(-a: Bool, +b: Bool, +c: Bool, +i: U32, +j: U32, +k: U32, e: {i == j : U32}, h: {a == b || c : Bool}) -> {U32.is_eq(i, k) || a == (U32.is_eq(j, k) || b) || c : Bool}:
  %Equal.sym(U32, i, j, e) : {U32.is_eq(_, k) || a == (U32.is_eq(j, k) || b) || c : Bool}
  %Equal.sym(Bool, a, b || c, h) : {U32.is_eq(j, k) || _ == (U32.is_eq(j, k) || b) || c : Bool}
  Equal.sym(Bool, (U32.is_eq(j, k) || b) || c, U32.is_eq(j, k) || (b || c), Bs.or.assoc(U32.is_eq(j, k), b, c))

def keys.node(~V: Data, x: Maybe<&2, V>, mk: Maybe<&2, U32>, +lo: Tr.Tree<Maybe<&2, V>>, +hi: Tr.Tree<Maybe<&2, V>>, +p: Way(), +acc: L.Us(), +k: U32,
  em: {Ta.Path.key(p, 0) == mk : Maybe<&2, U32>}, low: Low(V, x, mk),
  h: {I.has(go(~V, lo, Con{False{}, p}, go(~V, hi, Con{True{}, p}, acc)), k) == in_all(V, sides(V, lo, hi, p), k) || I.has(acc, k) : Bool}) ->
  {I.has(go(~V, Tr.Tree.node{x, lo, hi}, p, acc), k) == in_all(V, List.append(&2, Ta.Entry<V>, Ta.Maybe.entry(V, x, mk), sides(V, lo, hi, p)), k) || I.has(acc, k) : Bool}:
  match x mk:
    case None{} _:
      h
    case Some{+v} None{}:
      K.ff({I.has(go(~V, Tr.Tree.node{Some{v}, lo, hi}, p, acc), k) == in_all(V, sides(V, lo, hi, p), k) || I.has(acc, k) : Bool}, low)
    case Some{_} Some{+j}:
      keys.some(I.has(go(~V, lo, Con{False{}, p}, go(~V, hi, Con{True{}, p}, acc)), k), in_all(V, sides(V, lo, hi, p), k), I.has(acc, k), at(p), j, k, key.here(p, j, em), h)

def keys.go(~V: Data, t: Tr.Tree<Maybe<&2, V>>, +p: Way(), +acc: L.Us(), +k: U32, f: Fit.at(V, t, p)) -> {I.has(go(~V, t, p, acc), k) == in_all(V, Ta.Tab.entries(V, t, p), k) || I.has(acc, k) : Bool}:
  match t f:
    case Tr.Tree.none{} _:
      {==}
    case Tr.Tree.node{+x, +lo, +hi} Tuple{low, Tuple{+fl, +fh}}:
      keys.node(~V, x, Ta.Path.key(p, 0), lo, hi, p, acc, k, {==}, low, keys.sides(~V, lo, hi, p, acc, k, +a => keys.go(~V, lo, Con{False{}, p}, a, k, fl), +a => keys.go(~V, hi, Con{True{}, p}, a, k, fh)))

def in.yes(-V: Data, es: List<&2, Ta.Entry<V>>, +k: U32, +v: V, h: Ta.In(Ta.Entry<V>, Ta.Entry{k, v}, es)) -> {in_all(V, es, k) == True{} : Bool}:
  match es h:
    case Nil{} h:
      Empty.absurd({False{} == True{} : Bool}, h)
    case Con{Ta.Entry{+j, +w}, +r} Inl{e}:
      %Equal.cong(Ta.Entry<V>, U32, z => Ta.entry.k(V, z), Ta.Entry{k, v}, Ta.Entry{j, w}, e) : {U32.is_eq(_, k) || in_all(V, r, k) == True{} : Bool}
      %Equal.sym(Bool, U32.is_eq(k, k), True{}, Q.eq.same(k)) : {_ || in_all(V, r, k) == True{} : Bool}
      {==}
    case Con{Ta.Entry{+j, +w}, +r} Inr{g}:
      %Equal.sym(Bool, in_all(V, r, k), True{}, in.yes(V, r, k, v, g)) : {U32.is_eq(j, k) || _ == True{} : Bool}
      K.or.t(U32.is_eq(j, k))

def More(-V: Data, es: List<&2, Ta.Entry<V>>, k: U32) -> Type:
  Sigma<&2, &1, V, +v => Ta.In(Ta.Entry<V>, Ta.Entry{k, v}, es)>

def more.on(-V: Data, +j: U32, +w: V, +r: List<&2, Ta.Entry<V>>, +k: U32, h: More(V, r, k)) -> More(V, Con{Ta.Entry{j, w}, r}, k):
  (+v, g) = h
  (v, Inr{g})

def in.of.if(-V: Data, c: Bool, +j: U32, +w: V, +r: List<&2, Ta.Entry<V>>, +k: U32, e: {U32.is_eq(j, k) == c : Bool}, h: {c || in_all(V, r, k) == True{} : Bool},
  ih: {in_all(V, r, k) == True{} : Bool} -> More(V, r, k)) -> More(V, Con{Ta.Entry{j, w}, r}, k):
  match c:
    case True{}:
      (w, Inl{(%Q.eq.of(j, k, e) : {Ta.Entry{_, w} == Ta.Entry{j, w} : Ta.Entry<V>}; {==})})
    case False{}:
      more.on(V, j, w, r, k, ih(h))

def in.of(-V: Data, es: List<&2, Ta.Entry<V>>, +k: U32, h: {in_all(V, es, k) == True{} : Bool}) -> More(V, es, k):
  match es:
    case Nil{}:
      K.ff(More(V, Nil{}, k), h)
    case Con{Ta.Entry{+j, +w}, +r}:
      in.of.if(V, U32.is_eq(j, k), j, w, r, k, {==}, h, g => in.of(V, r, k, g))

def got.is(-V: Data, -m: Maybe<&2, V>, -v: V, e: {m == Some{v} : Maybe<&2, V>}) -> {Maybe.is_some(&2, V, m) == True{} : Bool}:
  %Equal.sym(Maybe<&2, V>, m, Some{v}, e) : {Maybe.is_some(&2, V, _) == True{} : Bool}
  {==}

def out.is(~V: Data, +t: L.Dict(V), +k: U32, h: More(V, Ta.Tab.entries(V, t, Nil{}), k)) -> {L.Dict.has(~V, t, k) == True{} : Bool}:
  (+v, g) = h
  got.is(V, Tr.Tree.get(~V, t, k), v, Ta.tab.entries.out(~V, t, k, v, g))

def all.if(~V: Data, b: Bool, +t: L.Dict(V), +k: U32, m: Maybe<&2, V>, eb: {in_all(V, Ta.Tab.entries(V, t, Nil{}), k) == b : Bool}, +em: {Tr.Tree.get(~V, t, k) == m : Maybe<&2, V>}) -> {b == Maybe.is_some(&2, V, m) : Bool}:
  match b m:
    case True{} Some{_}:
      {==}
    case False{} None{}:
      {==}
    case True{} None{}:
      %em : {True{} == Maybe.is_some(&2, V, _) : Bool}
      Equal.sym(Bool, L.Dict.has(~V, t, k), True{}, out.is(~V, t, k, in.of(V, Ta.Tab.entries(V, t, Nil{}), k, eb)))
    case False{} Some{+v}:
      Equal.trans(Bool, False{}, in_all(V, Ta.Tab.entries(V, t, Nil{}), k), True{}, Equal.sym(Bool, in_all(V, Ta.Tab.entries(V, t, Nil{}), k), False{}, eb),
        in.yes(V, Ta.Tab.entries(V, t, Nil{}), k, v, Ta.tab.entries.in(~V, t, k, v, em)))

# LAW: a number is a key exactly when the tree has something there
def keys(~V: Data, +t: L.Dict(V), +k: U32, f: Fit(V, t)) -> {I.has(Tr.Tree.keys(~V, t), k) == L.Dict.has(~V, t, k) : Bool}:
  Equal.trans(Bool, I.has(Tr.Tree.keys(~V, t), k), in_all(V, Ta.Tab.entries(V, t, Nil{}), k), L.Dict.has(~V, t, k),
    Equal.trans(Bool, I.has(Tr.Tree.keys(~V, t), k), in_all(V, Ta.Tab.entries(V, t, Nil{}), k) || False{}, in_all(V, Ta.Tab.entries(V, t, Nil{}), k),
      keys.go(~V, t, Nil{}, Nil{}, k, f), K.or.f(in_all(V, Ta.Tab.entries(V, t, Nil{}), k))),
    all.if(~V, in_all(V, Ta.Tab.entries(V, t, Nil{}), k), t, k, Tr.Tree.get(~V, t, k), {==}, {==}))

# A use with real types, so that our solver checks the templates above
def real(+t: L.Marks(), +j: U32, +k: U32, +f: Fit(Unit, t)) -> {I.has(Tr.Tree.keys(~Unit, Tr.Tree.add(~Unit, Tr.Tree.del(~Unit, t, j), k, Unit{})), k) == L.Dict.has(~Unit, Tr.Tree.add(~Unit, Tr.Tree.del(~Unit, t, j), k, Unit{}), k) : Bool}:
  keys(~Unit, Tr.Tree.add(~Unit, Tr.Tree.del(~Unit, t, j), k, Unit{}), k, fit.add(~Unit, Tr.Tree.del(~Unit, t, j), k, Unit{}, fit.del(~Unit, t, j, f)))
