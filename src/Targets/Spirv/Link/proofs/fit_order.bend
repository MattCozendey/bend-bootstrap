# The order of the functions does not decide if a program fits
# =============================================================

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/bools.bend as Bls
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/max.bend as Mx
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Names/proof.bend as Np
import ../../../shared/label.bend as Lb
import ../../../shared/proofs/label_cells.bend as Lc
import ../../../shared/proofs/label_sorted.bend as Ls
import ../../Code/impl.bend as Cd
import ../impl.bend as Lk
import ../relocate.bend as Rl
import ../relocation.bend as Re
import ./cells_row.bend as R
import ./first_fits.bend as Ff
import ./first_link.bend as Fl
import ./first_row.bend as Fi
import ./fit_sizes.bend as Z
import ./homes.bend as H
import ./order.bend as Od
import ./pieces.bend as P
import ./slot_sums.bend as Su

def Name() -> Data:
  List<&2, Word(8n)>

# Frames
# ------

def max.swap(+a: Nat, +b: Nat, +m: Nat) -> {Nat.max(b, Nat.max(a, m)) == Nat.max(a, Nat.max(b, m)) : Nat}:
  Equal.trans(Nat, Nat.max(b, Nat.max(a, m)), Nat.max(Nat.max(b, a), m), Nat.max(a, Nat.max(b, m)), Mx.max.assoc(b, a, m),
    (%Su.max.comm(a, b) : {Nat.max(_, m) == Nat.max(a, Nat.max(b, m)) : Nat}; Equal.sym(Nat, Nat.max(a, Nat.max(b, m)), Nat.max(Nat.max(a, b), m), Mx.max.assoc(a, b, m))))

def top.two(a: Cd.Body, b: Cd.Body, +zs: Od.Fns(), +m: Nat) -> {Lk.Bodies.top(Con{a, Con{b, zs}}, m) == Lk.Bodies.top(Con{b, Con{a, zs}}, m) : Nat}:
  match a b:
    case Cd.Body{_, +k, _, _} Cd.Body{_, +l, _, _}:
      Equal.cong(Nat, Nat, x => Lk.Bodies.top(zs, x), Nat.max(l, Nat.max(k, m)), Nat.max(k, Nat.max(l, m)), max.swap(k, l, m))

def top.order(-xs: Od.Fns(), -ys: Od.Fns(), h: Od.Ord(xs, ys), +m: Nat) -> {Lk.Bodies.top(xs, m) == Lk.Bodies.top(ys, m) : Nat}:
  match h:
    case Re.Order.same{e}:
      %e : {Lk.Bodies.top(xs, m) == Lk.Bodies.top(_, m) : Nat}
      {==}
    case Re.Order.keep{+b, +x, +y, left, right, rest}:
      %Equal.sym(Od.Fns(), xs, Con{b, x}, left) : {Lk.Bodies.top(_, m) == Lk.Bodies.top(ys, m) : Nat}
      %Equal.sym(Od.Fns(), ys, Con{b, y}, right) : {Lk.Bodies.top(Con{b, x}, m) == Lk.Bodies.top(_, m) : Nat}
      %Equal.sym(Nat, Lk.Bodies.top(Con{b, x}, m), Lk.Bodies.top(x, Nat.max(H.Top(b), m)), Fl.top.con(b, x, m)) : {_ == Lk.Bodies.top(Con{b, y}, m) : Nat}
      %Equal.sym(Nat, Lk.Bodies.top(Con{b, y}, m), Lk.Bodies.top(y, Nat.max(H.Top(b), m)), Fl.top.con(b, y, m)) : {Lk.Bodies.top(x, Nat.max(H.Top(b), m)) == _ : Nat}
      top.order(x, y, rest, Nat.max(H.Top(b), m))
    case Re.Order.swap{+a, +b, +z, left, right}:
      %Equal.sym(Od.Fns(), xs, Con{a, Con{b, z}}, left) : {Lk.Bodies.top(_, m) == Lk.Bodies.top(ys, m) : Nat}
      %Equal.sym(Od.Fns(), ys, Con{b, Con{a, z}}, right) : {Lk.Bodies.top(Con{a, Con{b, z}}, m) == Lk.Bodies.top(_, m) : Nat}
      top.two(a, b, z, m)
    case Re.Order.then{+mid, first, last}:
      Equal.trans(Nat, Lk.Bodies.top(xs, m), Lk.Bodies.top(mid, m), Lk.Bodies.top(ys, m), top.order(xs, mid, first, m), top.order(mid, ys, last, m))

# Sums
# ----

# a sum over the functions
def Total(~f: Name() -> Cd.Body -> Nat, +k: Name(), xs: Od.Fns()) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{b, rest}:
      Nat.add(f(k, b), Total(~f, k, rest))

def total.order(~f: Name() -> Cd.Body -> Nat, +k: Name(), -xs: Od.Fns(), -ys: Od.Fns(), h: Od.Ord(xs, ys)) -> {Total(~f, k, xs) == Total(~f, k, ys) : Nat}:
  match h:
    case Re.Order.same{e}:
      %e : {Total(~f, k, xs) == Total(~f, k, _) : Nat}
      {==}
    case Re.Order.keep{+b, +x, +y, left, right, rest}:
      %Equal.sym(Od.Fns(), xs, Con{b, x}, left) : {Total(~f, k, _) == Total(~f, k, ys) : Nat}
      %Equal.sym(Od.Fns(), ys, Con{b, y}, right) : {Total(~f, k, Con{b, x}) == Total(~f, k, _) : Nat}
      Equal.cong(Nat, Nat, n => Nat.add(f(k, b), n), Total(~f, k, x), Total(~f, k, y), total.order(~f, k, x, y, rest))
    case Re.Order.swap{+a, +b, +z, left, right}:
      %Equal.sym(Od.Fns(), xs, Con{a, Con{b, z}}, left) : {Total(~f, k, _) == Total(~f, k, ys) : Nat}
      %Equal.sym(Od.Fns(), ys, Con{b, Con{a, z}}, right) : {Total(~f, k, Con{a, Con{b, z}}) == Total(~f, k, _) : Nat}
      K.add.swap(f(k, b), f(k, a), Total(~f, k, z))
    case Re.Order.then{+mid, first, last}:
      Equal.trans(Nat, Total(~f, k, xs), Total(~f, k, mid), Total(~f, k, ys), total.order(~f, k, xs, mid, first), total.order(~f, k, mid, ys, last))

def Long(_k: Name(), b: Cd.Body) -> Nat:
  Z.Body.len(b)

def lens.total(xs: Od.Fns()) -> {Z.Lens(xs) == Total(~Long, Nil{}, xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      Equal.cong(Nat, Nat, n => Nat.add(Z.Body.len(b), n), Z.Lens(rest), Total(~Long, Nil{}, rest), lens.total(rest))

def lens.order(+xs: Od.Fns(), +ys: Od.Fns(), h: Od.Ord(xs, ys)) -> {Z.Lens(xs) == Z.Lens(ys) : Nat}:
  %Equal.sym(Nat, Z.Lens(xs), Total(~Long, Nil{}, xs), lens.total(xs)) : {_ == Z.Lens(ys) : Nat}
  %Equal.sym(Nat, Z.Lens(ys), Total(~Long, Nil{}, ys), lens.total(ys)) : {Total(~Long, Nil{}, xs) == _ : Nat}
  total.order(~Long, Nil{}, xs, ys, h)

# Labels
# ------

def Ops.words(ws: P.Ws(), os: Lc.Ops()) -> Lc.Ops():
  match ws:
    case Nil{}:
      os
    case Con{Cd.Word32.label{k}, rest}:
      Ops.words(rest, Con{Lc.Op.more{k}, os})
    case Con{Cd.Word32.high{k, _}, rest}:
      Ops.words(rest, Con{Lc.Op.more{k}, os})
    case Con{_, rest}:
      Ops.words(rest, os)

def Ops.of(bs: Od.Fns(), os: Lc.Ops()) -> Lc.Ops():
  match bs:
    case Nil{}:
      os
    case Con{Cd.Body{_, _, _, ws}, rest}:
      Ops.of(rest, Ops.words(ws, os))

def words.run(ws: P.Ws(), +os: Lc.Ops()) -> {Lk.Labels.words(ws, Lc.Run(os)) == Lc.Run(Ops.words(ws, os)) : Lb.Labels}:
  match ws:
    case Nil{}:
      {==}
    case Con{Cd.Word32.label{+k}, +rest}:
      words.run(rest, Con{Lc.Op.more{k}, os})
    case Con{Cd.Word32.high{+k, _}, +rest}:
      words.run(rest, Con{Lc.Op.more{k}, os})
    case Con{Cd.Word32.k{_}, +rest}:
      words.run(rest, os)
    case Con{Cd.Word32.fn{_}, +rest}:
      words.run(rest, os)

def labels.run(bs: Od.Fns(), +os: Lc.Ops()) -> {Lk.Labels.of(bs, Lc.Run(os)) == Lc.Run(Ops.of(bs, os)) : Lb.Labels}:
  match bs:
    case Nil{}:
      {==}
    case Con{Cd.Body{_, _, _, +ws}, +rest}:
      %Equal.sym(Lb.Labels, Lk.Labels.words(ws, Lc.Run(os)), Lc.Run(Ops.words(ws, os)), words.run(ws, os)) : {Lk.Labels.of(rest, _) == Lc.Run(Ops.of(rest, Ops.words(ws, os))) : Lb.Labels}
      labels.run(rest, Ops.words(ws, os))

# how often a word names the label k
def One(+k: Name(), w: Cd.Word32) -> Nat:
  match w:
    case Cd.Word32.label{j}:
      Lc.Pick(Lb.Name.cmp(k, j), 1n, 0n)
    case Cd.Word32.high{j, _}:
      Lc.Pick(Lb.Name.cmp(k, j), 1n, 0n)
    case _:
      0n

def Uses.words(+k: Name(), ws: P.Ws()) -> Nat:
  match ws:
    case Nil{}:
      0n
    case Con{w, rest}:
      Nat.add(One(k, w), Uses.words(k, rest))

def Uses(+k: Name(), b: Cd.Body) -> Nat:
  match b:
    case Cd.Body{_, _, _, ws}:
      Uses.words(k, ws)

def pick.add(c: Cmp, +n: Nat) -> {Lc.Pick(c, 1n+n, n) == Nat.add(Lc.Pick(c, 1n, 0n), n) : Nat}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def count.one(+k: Name(), +j: Name(), +rest: P.Ws(), +os: Lc.Ops(), ih: {Lc.Count(Ops.words(rest, Con{Lc.Op.more{j}, os}), k) == Nat.add(Uses.words(k, rest), Lc.Count(Con{Lc.Op.more{j}, os}, k)) : Nat}) ->
  {Lc.Count(Ops.words(rest, Con{Lc.Op.more{j}, os}), k) == Nat.add(Nat.add(Lc.Pick(Lb.Name.cmp(k, j), 1n, 0n), Uses.words(k, rest)), Lc.Count(os, k)) : Nat}:
  +p = Lc.Pick(Lb.Name.cmp(k, j), 1n, 0n)
  +u = Uses.words(k, rest)
  +n = Lc.Count(os, k)
  %Equal.sym(Nat, Nat.add(Nat.add(p, u), n), Nat.add(p, Nat.add(u, n)), K.add.assoc(p, u, n)) : {Lc.Count(Ops.words(rest, Con{Lc.Op.more{j}, os}), k) == _ : Nat}
  %K.add.swap(p, u, n) : {Lc.Count(Ops.words(rest, Con{Lc.Op.more{j}, os}), k) == _ : Nat}
  %pick.add(Lb.Name.cmp(k, j), n) : {Lc.Count(Ops.words(rest, Con{Lc.Op.more{j}, os}), k) == Nat.add(u, _) : Nat}
  ih

def count.words(ws: P.Ws(), +os: Lc.Ops(), +k: Name()) -> {Lc.Count(Ops.words(ws, os), k) == Nat.add(Uses.words(k, ws), Lc.Count(os, k)) : Nat}:
  match ws:
    case Nil{}:
      {==}
    case Con{Cd.Word32.label{+j}, +rest}:
      count.one(k, j, rest, os, count.words(rest, Con{Lc.Op.more{j}, os}, k))
    case Con{Cd.Word32.high{+j, _}, +rest}:
      count.one(k, j, rest, os, count.words(rest, Con{Lc.Op.more{j}, os}, k))
    case Con{Cd.Word32.k{_}, +rest}:
      count.words(rest, os, k)
    case Con{Cd.Word32.fn{_}, +rest}:
      count.words(rest, os, k)

def count.of(bs: Od.Fns(), +os: Lc.Ops(), +k: Name()) -> {Lc.Count(Ops.of(bs, os), k) == Nat.add(Total(~Uses, k, bs), Lc.Count(os, k)) : Nat}:
  match bs:
    case Nil{}:
      {==}
    case Con{Cd.Body{_, _, _, +ws}, +rest}:
      +u = Uses.words(k, ws)
      +t = Total(~Uses, k, rest)
      +n = Lc.Count(os, k)
      %Equal.sym(Nat, Nat.add(Nat.add(u, t), n), Nat.add(u, Nat.add(t, n)), K.add.assoc(u, t, n)) : {Lc.Count(Ops.of(rest, Ops.words(ws, os)), k) == _ : Nat}
      %K.add.swap(u, t, n) : {Lc.Count(Ops.of(rest, Ops.words(ws, os)), k) == _ : Nat}
      %count.words(ws, os, k) : {Lc.Count(Ops.of(rest, Ops.words(ws, os)), k) == Nat.add(t, _) : Nat}
      count.of(rest, Ops.words(ws, os), k)

def count.order(+xs: Od.Fns(), +ys: Od.Fns(), +k: Name(), h: Od.Ord(xs, ys)) -> {Lc.Count(Ops.of(xs, Nil{}), k) == Lc.Count(Ops.of(ys, Nil{}), k) : Nat}:
  %Equal.sym(Nat, Lc.Count(Ops.of(xs, Nil{}), k), Nat.add(Total(~Uses, k, xs), 0n), count.of(xs, Nil{}, k)) : {_ == Lc.Count(Ops.of(ys, Nil{}), k) : Nat}
  %Equal.sym(Nat, Lc.Count(Ops.of(ys, Nil{}), k), Nat.add(Total(~Uses, k, ys), 0n), count.of(ys, Nil{}, k)) : {Nat.add(Total(~Uses, k, xs), 0n) == _ : Nat}
  Equal.cong(Nat, Nat, n => Nat.add(n, 0n), Total(~Uses, k, xs), Total(~Uses, k, ys), total.order(~Uses, k, xs, ys, h))

def half.go(ks: Lc.Names(), +xs: Od.Fns(), +ys: Od.Fns(), +h: Od.Ord(xs, ys)) -> Ls.All(Name(), ks, k => {Lc.Count(Ops.of(xs, Nil{}), k) == Lc.Count(Ops.of(ys, Nil{}), k) : Nat}):
  match ks:
    case Nil{}:
      Unit{}
    case Con{+k, +rest}:
      (count.order(xs, ys, k, h), half.go(rest, xs, ys, h))

def agree(+xs: Od.Fns(), +ys: Od.Fns(), +h: Od.Ord(xs, ys)) -> Lc.Agree(Ops.of(xs, Nil{}), Ops.of(ys, Nil{})):
  (half.go(Lc.Of(Ops.of(xs, Nil{})), xs, ys, h), half.go(Lc.Of(Ops.of(ys, Nil{})), ys, xs, Od.sym(xs, ys, h)))

def labels.order(+xs: Od.Fns(), +ys: Od.Fns(), +h: Od.Ord(xs, ys)) -> {Ff.LabelsFit(xs) == Ff.LabelsFit(ys) : Bool}:
  %Equal.sym(Lb.Labels, Lk.Labels.of(xs, Lb.Labels.none()), Lc.Run(Ops.of(xs, Nil{})), labels.run(xs, Nil{})) : {Lk.Labels.fit(_) == Ff.LabelsFit(ys) : Bool}
  %Equal.sym(Lb.Labels, Lk.Labels.of(ys, Lb.Labels.none()), Lc.Run(Ops.of(ys, Nil{})), labels.run(ys, Nil{})) : {Lk.Labels.fit(Lc.Run(Ops.of(xs, Nil{}))) == Lk.Labels.fit(_) : Bool}
  Equal.cong(Lc.Names(), Bool, os => Lk.Labels.fit.go(os, 0), Lb.Labels.others(Lc.Run(Ops.of(xs, Nil{}))), Lb.Labels.others(Lc.Run(Ops.of(ys, Nil{}))), Lc.others.same(Ops.of(xs, Nil{}), Ops.of(ys, Nil{}), agree(xs, ys, h)))

# Names
# -----

def Key(b: Cd.Body) -> Name():
  Lk.Body.key(b)

def None.at(+k: Name(), +t: R.Names()) -> Bool:
  Maybe.is_none(&2, Nat, Nm.Trie.get(Nat, k, t))

# no function has a name of t
def Out(xs: Od.Fns(), +t: R.Names()) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{b, rest}:
      None.at(Key(b), t) && Out(rest, t)

def Has(+k: Name(), xs: Od.Fns()) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{b, rest}:
      Bool.or(Sd.Name.is_eq(Key(b), k), Has(k, rest))

# no name comes twice
def Dist(xs: Od.Fns()) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{b, +rest}:
      Bool.not(Has(Key(b), rest)) && Dist(rest)

def at.set(c: Bool, +k: Name(), +j: Name(), +i: Nat, +t: R.Names(), +e: {Sd.Name.is_eq(k, j) == c : Bool}) -> {None.at(k, Nm.Trie.set(Nat, j, Some{i}, t)) == (Bool.not(c) && None.at(k, t)) : Bool}:
  match c:
    case True{}:
      %Equal.sym(Name(), k, j, Np.name.eq(k, j, e)) : {None.at(_, Nm.Trie.set(Nat, j, Some{i}, t)) == False{} : Bool}
      %Equal.sym(Maybe<&2, Nat>, Nm.Trie.get(Nat, j, Nm.Trie.set(Nat, j, Some{i}, t)), Some{i}, Np.get.same(Nat, j, Some{i}, t)) : {Maybe.is_none(&2, Nat, _) == False{} : Bool}
      {==}
    case False{}:
      Equal.cong(Maybe<&2, Nat>, Bool, m => Maybe.is_none(&2, Nat, m), Nm.Trie.get(Nat, k, Nm.Trie.set(Nat, j, Some{i}, t)), Nm.Trie.get(Nat, k, t), Np.get.other(Nat, k, j, Some{i}, t, e))

def out.bools(c: Bool, n: Bool, o: Bool, h: Bool) -> {((Bool.not(c) && n) && (o && Bool.not(h))) == ((n && o) && Bool.not(Bool.or(c, h))) : Bool}:
  match c n o:
    case True{} True{} True{}:
      {==}
    case True{} True{} False{}:
      {==}
    case True{} False{} _:
      {==}
    case False{} True{} True{}:
      {==}
    case False{} True{} False{}:
      {==}
    case False{} False{} _:
      {==}

def out.set(xs: Od.Fns(), +j: Name(), +i: Nat, +t: R.Names()) -> {Out(xs, Nm.Trie.set(Nat, j, Some{i}, t)) == (Out(xs, t) && Bool.not(Has(j, xs))) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      +k = Key(b)
      +c = Sd.Name.is_eq(k, j)
      %Equal.sym(Bool, None.at(k, Nm.Trie.set(Nat, j, Some{i}, t)), Bool.not(c) && None.at(k, t), at.set(c, k, j, i, t, {==})) :
        {(_ && Out(rest, Nm.Trie.set(Nat, j, Some{i}, t))) == ((None.at(k, t) && Out(rest, t)) && Bool.not(Bool.or(c, Has(j, rest)))) : Bool}
      %Equal.sym(Bool, Out(rest, Nm.Trie.set(Nat, j, Some{i}, t)), Out(rest, t) && Bool.not(Has(j, rest)), out.set(rest, j, i, t)) :
        {((Bool.not(c) && None.at(k, t)) && _) == ((None.at(k, t) && Out(rest, t)) && Bool.not(Bool.or(c, Has(j, rest)))) : Bool}
      out.bools(c, None.at(k, t), Out(rest, t), Has(j, rest))

def free.bools(n: Bool, o: Bool, h: Bool, d: Bool) -> {(n && ((o && h) && d)) == ((n && o) && (h && d)) : Bool}:
  match n o:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} _:
      {==}

def free.is(xs: Od.Fns(), +t: R.Names(), +j: Nat) -> {Fi.Free(xs, t, j) == (Out(xs, t) && Dist(xs)) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      +k = Key(b)
      +t1 = Nm.Trie.set(Nat, k, Some{j}, t)
      +end = (None.at(k, t) && Out(rest, t)) && (Bool.not(Has(k, rest)) && Dist(rest))
      %Equal.sym(Bool, Fi.Free(rest, t1, Nat.add(j, Rl.Body.pieces(b))), Out(rest, t1) && Dist(rest), free.is(rest, t1, Nat.add(j, Rl.Body.pieces(b)))) : {(None.at(k, t) && _) == end : Bool}
      %Equal.sym(Bool, Out(rest, t1), Out(rest, t) && Bool.not(Has(k, rest)), out.set(rest, k, j, t)) : {(None.at(k, t) && (_ && Dist(rest))) == end : Bool}
      free.bools(None.at(k, t), Out(rest, t), Bool.not(Has(k, rest)), Dist(rest))

def and.swap(a: Bool, b: Bool, +c: Bool) -> {(a && (b && c)) == (b && (a && c)) : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def or.swap(a: Bool, b: Bool, +c: Bool) -> {Bool.or(a, Bool.or(b, c)) == Bool.or(b, Bool.or(a, c)) : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def out.order(-xs: Od.Fns(), -ys: Od.Fns(), +t: R.Names(), h: Od.Ord(xs, ys)) -> {Out(xs, t) == Out(ys, t) : Bool}:
  match h:
    case Re.Order.same{e}:
      %e : {Out(xs, t) == Out(_, t) : Bool}
      {==}
    case Re.Order.keep{+b, +x, +y, left, right, rest}:
      %Equal.sym(Od.Fns(), xs, Con{b, x}, left) : {Out(_, t) == Out(ys, t) : Bool}
      %Equal.sym(Od.Fns(), ys, Con{b, y}, right) : {Out(Con{b, x}, t) == Out(_, t) : Bool}
      Equal.cong(Bool, Bool, o => None.at(Key(b), t) && o, Out(x, t), Out(y, t), out.order(x, y, t, rest))
    case Re.Order.swap{+a, +b, +z, left, right}:
      %Equal.sym(Od.Fns(), xs, Con{a, Con{b, z}}, left) : {Out(_, t) == Out(ys, t) : Bool}
      %Equal.sym(Od.Fns(), ys, Con{b, Con{a, z}}, right) : {Out(Con{a, Con{b, z}}, t) == Out(_, t) : Bool}
      and.swap(None.at(Key(a), t), None.at(Key(b), t), Out(z, t))
    case Re.Order.then{+mid, first, last}:
      Equal.trans(Bool, Out(xs, t), Out(mid, t), Out(ys, t), out.order(xs, mid, t, first), out.order(mid, ys, t, last))

def has.order(-xs: Od.Fns(), -ys: Od.Fns(), +k: Name(), h: Od.Ord(xs, ys)) -> {Has(k, xs) == Has(k, ys) : Bool}:
  match h:
    case Re.Order.same{e}:
      %e : {Has(k, xs) == Has(k, _) : Bool}
      {==}
    case Re.Order.keep{+b, +x, +y, left, right, rest}:
      %Equal.sym(Od.Fns(), xs, Con{b, x}, left) : {Has(k, _) == Has(k, ys) : Bool}
      %Equal.sym(Od.Fns(), ys, Con{b, y}, right) : {Has(k, Con{b, x}) == Has(k, _) : Bool}
      Equal.cong(Bool, Bool, o => Bool.or(Sd.Name.is_eq(Key(b), k), o), Has(k, x), Has(k, y), has.order(x, y, k, rest))
    case Re.Order.swap{+a, +b, +z, left, right}:
      %Equal.sym(Od.Fns(), xs, Con{a, Con{b, z}}, left) : {Has(k, _) == Has(k, ys) : Bool}
      %Equal.sym(Od.Fns(), ys, Con{b, Con{a, z}}, right) : {Has(k, Con{a, Con{b, z}}) == Has(k, _) : Bool}
      or.swap(Sd.Name.is_eq(Key(a), k), Sd.Name.is_eq(Key(b), k), Has(k, z))
    case Re.Order.then{+mid, first, last}:
      Equal.trans(Bool, Has(k, xs), Has(k, mid), Has(k, ys), has.order(xs, mid, k, first), has.order(mid, ys, k, last))

def eq.turn(+j: Name(), +k: Name(), +e: {Sd.Name.is_eq(j, k) == True{} : Bool}) -> {Sd.Name.is_eq(k, j) == True{} : Bool}:
  %Equal.sym(Name(), j, k, Np.name.eq(j, k, e)) : {Sd.Name.is_eq(k, _) == True{} : Bool}
  Np.name.refl(k)

def eq.sym(+j: Name(), +k: Name()) -> {Sd.Name.is_eq(j, k) == Sd.Name.is_eq(k, j) : Bool}:
  Bls.same(Sd.Name.is_eq(j, k), Sd.Name.is_eq(k, j), e => eq.turn(j, k, e), e => eq.turn(k, j, e))

def dist.bools(e: Bool, a: Bool, b: Bool, +d: Bool) -> {(Bool.not(Bool.or(e, a)) && (Bool.not(b) && d)) == (Bool.not(Bool.or(e, b)) && (Bool.not(a) && d)) : Bool}:
  match e a b:
    case True{} _ _:
      {==}
    case False{} True{} True{}:
      {==}
    case False{} True{} False{}:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} False{} False{}:
      {==}

def dist.order(-xs: Od.Fns(), -ys: Od.Fns(), h: Od.Ord(xs, ys)) -> {Dist(xs) == Dist(ys) : Bool}:
  match h:
    case Re.Order.same{e}:
      %e : {Dist(xs) == Dist(_) : Bool}
      {==}
    case Re.Order.keep{+b, +x, +y, left, right, +rest}:
      %Equal.sym(Od.Fns(), xs, Con{b, x}, left) : {Dist(_) == Dist(ys) : Bool}
      %Equal.sym(Od.Fns(), ys, Con{b, y}, right) : {Dist(Con{b, x}) == Dist(_) : Bool}
      K.cong2(Bool, Bool, Bool, p => q => Bool.not(p) && q, Has(Key(b), x), Has(Key(b), y), Dist(x), Dist(y), has.order(x, y, Key(b), rest), dist.order(x, y, rest))
    case Re.Order.swap{+a, +b, +z, left, right}:
      %Equal.sym(Od.Fns(), xs, Con{a, Con{b, z}}, left) : {Dist(_) == Dist(ys) : Bool}
      %Equal.sym(Od.Fns(), ys, Con{b, Con{a, z}}, right) : {Dist(Con{a, Con{b, z}}) == Dist(_) : Bool}
      %eq.sym(Key(b), Key(a)) : {Dist(Con{a, Con{b, z}}) == (Bool.not(Bool.or(_, Has(Key(b), z))) && (Bool.not(Has(Key(a), z)) && Dist(z))) : Bool}
      dist.bools(Sd.Name.is_eq(Key(b), Key(a)), Has(Key(a), z), Has(Key(b), z), Dist(z))
    case Re.Order.then{+mid, first, last}:
      Equal.trans(Bool, Dist(xs), Dist(mid), Dist(ys), dist.order(xs, mid, first), dist.order(mid, ys, last))

def free.order(+xs: Od.Fns(), +ys: Od.Fns(), +t: R.Names(), +j: Nat, +h: Od.Ord(xs, ys)) -> {Fi.Free(xs, t, j) == Fi.Free(ys, t, j) : Bool}:
  %Equal.sym(Bool, Fi.Free(xs, t, j), Out(xs, t) && Dist(xs), free.is(xs, t, j)) : {_ == Fi.Free(ys, t, j) : Bool}
  %Equal.sym(Bool, Fi.Free(ys, t, j), Out(ys, t) && Dist(ys), free.is(ys, t, j)) : {(Out(xs, t) && Dist(xs)) == _ : Bool}
  K.cong2(Bool, Bool, Bool, p => q => p && q, Out(xs, t), Out(ys, t), Dist(xs), Dist(ys), out.order(xs, ys, t, h), dist.order(xs, ys, h))

# All tests
# ---------

def tail.order(+xs: Od.Fns(), +ys: Od.Fns(), h: Od.Ord(xs, ys)) -> Od.Ord(Fl.Tail(xs), Fl.Tail(ys)):
  Od.cons(Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), xs, ys, h)

def boot.order(+xs: Od.Fns(), +ys: Od.Fns(), h: Od.Ord(xs, ys)) -> {Fl.Boot(xs) == Fl.Boot(ys) : Cd.Body}:
  Equal.cong(Nat, Cd.Body, n => Re.Boot(U32.from_nat(n)), Lk.Bodies.top(xs, 8n), Lk.Bodies.top(ys, 8n), top.order(xs, ys, h, 8n))

def rests.order(+boot: Cd.Body, +xs: Od.Fns(), +ys: Od.Fns(), +h: Od.Ord(xs, ys)) ->
  {(Fi.Free(Fl.Tail(xs), Fi.Boot.names(boot), Rl.Body.pieces(boot)) && (Ff.LabelsFit(Con{boot, Fl.Tail(xs)}) && Ff.Few(Con{boot, Fl.Tail(xs)}, Ff.Lim()))) ==
    (Fi.Free(Fl.Tail(ys), Fi.Boot.names(boot), Rl.Body.pieces(boot)) && (Ff.LabelsFit(Con{boot, Fl.Tail(ys)}) && Ff.Few(Con{boot, Fl.Tail(ys)}, Ff.Lim()))) : Bool}:
  +t = tail.order(xs, ys, h)
  +a : Od.Fns() = Con{boot, Fl.Tail(xs)}
  +b : Od.Fns() = Con{boot, Fl.Tail(ys)}
  +w = Od.cons(boot, Fl.Tail(xs), Fl.Tail(ys), t)
  K.cong2(Bool, Bool, Bool, p => q => p && q, Fi.Free(Fl.Tail(xs), Fi.Boot.names(boot), Rl.Body.pieces(boot)), Fi.Free(Fl.Tail(ys), Fi.Boot.names(boot), Rl.Body.pieces(boot)),
    Ff.LabelsFit(a) && Ff.Few(a, Ff.Lim()), Ff.LabelsFit(b) && Ff.Few(b, Ff.Lim()),
    free.order(Fl.Tail(xs), Fl.Tail(ys), Fi.Boot.names(boot), Rl.Body.pieces(boot), t),
    K.cong2(Bool, Bool, Bool, p => q => p && q, Ff.LabelsFit(a), Ff.LabelsFit(b), Ff.Few(a, Ff.Lim()), Ff.Few(b, Ff.Lim()), labels.order(a, b, w),
      Equal.cong(Nat, Bool, n => Nat.is_le(Nat.add(5n, n), U32.to_nat(Ff.Lim())), Z.Lens(a), Z.Lens(b), lens.order(a, b, w))))

# LAW: two orders of the same functions fit or do not fit together
def fresh.order(+xs: Od.Fns(), +ys: Od.Fns(), +most: U32, +h: Od.Ord(xs, ys)) -> {Ff.Fresh(xs, most) == Ff.Fresh(ys, most) : Bool}:
  %Equal.sym(Bool, Ff.Fresh(xs, most), Ff.Asks(xs, most), Ff.fresh.is(xs, most)) : {_ == Ff.Fresh(ys, most) : Bool}
  %Equal.sym(Bool, Ff.Fresh(ys, most), Ff.Asks(ys, most), Ff.fresh.is(ys, most)) : {Ff.Asks(xs, most) == _ : Bool}
  +cap = U32.to_nat(Bool.pick(U32, U32.is_lt(most, 16777216), most, 16777215))
  K.cong2(Bool, Bool, Bool, p => q => p && q, Ff.Top.fits(xs, most), Ff.Top.fits(ys, most),
    Ff.Free(xs) && (Ff.LabelsFit(Ff.Whole(xs)) && Ff.Few(Ff.Whole(xs), Ff.Lim())), Ff.Free(ys) && (Ff.LabelsFit(Ff.Whole(ys)) && Ff.Few(Ff.Whole(ys), Ff.Lim())),
    Equal.cong(Nat, Bool, n => Nat.is_le(n, cap), Lk.Bodies.top(xs, 8n), Lk.Bodies.top(ys, 8n), top.order(xs, ys, h, 8n)),
    (%boot.order(xs, ys, h) : {(Ff.Free(xs) && (Ff.LabelsFit(Ff.Whole(xs)) && Ff.Few(Ff.Whole(xs), Ff.Lim()))) ==
        (Fi.Free(Fl.Tail(ys), Fi.Boot.names(_), Rl.Body.pieces(_)) && (Ff.LabelsFit(Con{_, Fl.Tail(ys)}) && Ff.Few(Con{_, Fl.Tail(ys)}, Ff.Lim()))) : Bool};
      rests.order(Fl.Boot(xs), xs, ys, h)))
