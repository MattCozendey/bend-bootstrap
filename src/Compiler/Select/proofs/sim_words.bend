# selection: the words of a call are those that Flow counts
# =========================================================

import Base
import ../../shared/wasm/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_round.bend as Rd

# Values
# ------

def add.eq(+a: Nat, +b: Nat, +c: Nat, +d: Nat, e: {a == b : Nat}, g: {c == d : Nat}) -> {Nat.add(a, c) == Nat.add(b, d) : Nat}:
  %Equal.sym(Nat, a, b, e) : {Nat.add(_, c) == Nat.add(b, d) : Nat}
  %Equal.sym(Nat, c, d, g) : {Nat.add(b, _) == Nat.add(b, d) : Nat}
  {==}

# the words of two trees
def pair.eq(+x: Gc.Tree, +y: Gc.Tree, +a: Nat, +b: Nat, e: {Gc.Tree.words(x) == a : Nat}, g: {Gc.Tree.words(y) == b : Nat}) -> {Gc.Tree.words(Re.Pair.trees(x, y)) == Nat.add(a, b) : Nat}:
  add.eq(Gc.Tree.words(x), a, Nat.add(Gc.Tree.words(y), 0n), b, e, Equal.trans(Nat, Nat.add(Gc.Tree.words(y), 0n), Gc.Tree.words(y), b, K.add.zero(Gc.Tree.words(y)), g))

def List.is(p: Re.Place) -> Bool:
  match p:
    case Re.Place.value{}:
      False{}
    case _:
      True{}

# the list of the values vs has as many trees
def count(vs: Fl.Val, p: Re.Place, +h: Ss.T(Re.Val.is_good(vs, p)), l: Ss.T(List.is(p))) -> {Gc.Tree.count(Re.Val.tree(vs, True{})) == Fl.Val.length(vs) : Nat}:
  match vs p:
    case Fl.Val.con{+a, +b} Re.Place.held{}:
      Equal.cong(Nat, Nat, n => 1n+n, Gc.Tree.count(Re.Val.tree(b, True{})), Fl.Val.length(b), count(b, Re.Place.held{}, K.and.r(Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.held{}), h), {==}))
    case Fl.Val.con{+a, +b} Re.Place.fields{}:
      Equal.cong(Nat, Nat, n => 1n+n, Gc.Tree.count(Re.Val.tree(b, True{})), Fl.Val.length(b), count(b, Re.Place.fields{}, K.and.r(Fl.Val.is_term(a) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.fields{}), h), {==}))
    case Fl.Val.con{+a, +b} Re.Place.value{}:
      K.ff({1n+Gc.Tree.count(Re.Val.tree(b, True{})) == 1n+Fl.Val.length(b) : Nat}, l)
    case Fl.Val.nil{} _:
      {==}
    case Fl.Val.lab{+k1} Re.Place.held{}:
      K.ff({Gc.Tree.count(Re.Val.tree(Fl.Val.lab{k1}, True{})) == Fl.Val.length(Fl.Val.lab{k1}) : Nat}, h)
    case Fl.Val.lab{+k1} Re.Place.fields{}:
      K.ff({Gc.Tree.count(Re.Val.tree(Fl.Val.lab{k1}, True{})) == Fl.Val.length(Fl.Val.lab{k1}) : Nat}, h)
    case Fl.Val.lab{+k1} Re.Place.value{}:
      K.ff({Gc.Tree.count(Re.Val.tree(Fl.Val.lab{k1}, True{})) == Fl.Val.length(Fl.Val.lab{k1}) : Nat}, l)
    case Fl.Val.rfl{} Re.Place.held{}:
      K.ff({Gc.Tree.count(Re.Val.tree(Fl.Val.rfl{}, True{})) == Fl.Val.length(Fl.Val.rfl{}) : Nat}, h)
    case Fl.Val.rfl{} Re.Place.fields{}:
      K.ff({Gc.Tree.count(Re.Val.tree(Fl.Val.rfl{}, True{})) == Fl.Val.length(Fl.Val.rfl{}) : Nat}, h)
    case Fl.Val.rfl{} Re.Place.value{}:
      K.ff({Gc.Tree.count(Re.Val.tree(Fl.Val.rfl{}, True{})) == Fl.Val.length(Fl.Val.rfl{}) : Nat}, l)
    case Fl.Val.opq{} Re.Place.held{}:
      K.ff({Gc.Tree.count(Re.Val.tree(Fl.Val.opq{}, True{})) == Fl.Val.length(Fl.Val.opq{}) : Nat}, h)
    case Fl.Val.opq{} Re.Place.fields{}:
      K.ff({Gc.Tree.count(Re.Val.tree(Fl.Val.opq{}, True{})) == Fl.Val.length(Fl.Val.opq{}) : Nat}, h)
    case Fl.Val.opq{} Re.Place.value{}:
      K.ff({Gc.Tree.count(Re.Val.tree(Fl.Val.opq{}, True{})) == Fl.Val.length(Fl.Val.opq{}) : Nat}, l)
    case Fl.Val.tup{+q1, +a1, +b1} Re.Place.held{}:
      K.ff({Gc.Tree.count(Re.Val.tree(Fl.Val.tup{q1, a1, b1}, True{})) == Fl.Val.length(Fl.Val.tup{q1, a1, b1}) : Nat}, h)
    case Fl.Val.tup{+q1, +a1, +b1} Re.Place.fields{}:
      K.ff({Gc.Tree.count(Re.Val.tree(Fl.Val.tup{q1, a1, b1}, True{})) == Fl.Val.length(Fl.Val.tup{q1, a1, b1}) : Nat}, h)
    case Fl.Val.tup{+q1, +a1, +b1} Re.Place.value{}:
      K.ff({Gc.Tree.count(Re.Val.tree(Fl.Val.tup{q1, a1, b1}, True{})) == Fl.Val.length(Fl.Val.tup{q1, a1, b1}) : Nat}, l)
    case Fl.Val.ctor{+k1, +vs1} Re.Place.held{}:
      K.ff({Gc.Tree.count(Re.Val.tree(Fl.Val.ctor{k1, vs1}, True{})) == Fl.Val.length(Fl.Val.ctor{k1, vs1}) : Nat}, h)
    case Fl.Val.ctor{+k1, +vs1} Re.Place.fields{}:
      K.ff({Gc.Tree.count(Re.Val.tree(Fl.Val.ctor{k1, vs1}, True{})) == Fl.Val.length(Fl.Val.ctor{k1, vs1}) : Nat}, h)
    case Fl.Val.ctor{+k1, +vs1} Re.Place.value{}:
      K.ff({Gc.Tree.count(Re.Val.tree(Fl.Val.ctor{k1, vs1}, True{})) == Fl.Val.length(Fl.Val.ctor{k1, vs1}) : Nat}, l)
    case Fl.Val.nat{+n1} Re.Place.held{}:
      K.ff({Gc.Tree.count(Re.Val.tree(Fl.Val.nat{n1}, True{})) == Fl.Val.length(Fl.Val.nat{n1}) : Nat}, h)
    case Fl.Val.nat{+n1} Re.Place.fields{}:
      K.ff({Gc.Tree.count(Re.Val.tree(Fl.Val.nat{n1}, True{})) == Fl.Val.length(Fl.Val.nat{n1}) : Nat}, h)
    case Fl.Val.nat{+n1} Re.Place.value{}:
      K.ff({Gc.Tree.count(Re.Val.tree(Fl.Val.nat{n1}, True{})) == Fl.Val.length(Fl.Val.nat{n1}) : Nat}, l)
    case Fl.Val.u32{+u1} Re.Place.held{}:
      K.ff({Gc.Tree.count(Re.Val.tree(Fl.Val.u32{u1}, True{})) == Fl.Val.length(Fl.Val.u32{u1}) : Nat}, h)
    case Fl.Val.u32{+u1} Re.Place.fields{}:
      K.ff({Gc.Tree.count(Re.Val.tree(Fl.Val.u32{u1}, True{})) == Fl.Val.length(Fl.Val.u32{u1}) : Nat}, h)
    case Fl.Val.u32{+u1} Re.Place.value{}:
      K.ff({Gc.Tree.count(Re.Val.tree(Fl.Val.u32{u1}, True{})) == Fl.Val.length(Fl.Val.u32{u1}) : Nat}, l)
    case Fl.Val.word{+n1, +w1} Re.Place.held{}:
      K.ff({Gc.Tree.count(Re.Val.tree(Fl.Val.word{n1, w1}, True{})) == Fl.Val.length(Fl.Val.word{n1, w1}) : Nat}, h)
    case Fl.Val.word{+n1, +w1} Re.Place.fields{}:
      K.ff({Gc.Tree.count(Re.Val.tree(Fl.Val.word{n1, w1}, True{})) == Fl.Val.length(Fl.Val.word{n1, w1}) : Nat}, h)
    case Fl.Val.word{+n1, +w1} Re.Place.value{}:
      K.ff({Gc.Tree.count(Re.Val.tree(Fl.Val.word{n1, w1}, True{})) == Fl.Val.length(Fl.Val.word{n1, w1}) : Nat}, l)
    case Fl.Val.odd{+k1} Re.Place.held{}:
      K.ff({Gc.Tree.count(Re.Val.tree(Fl.Val.odd{k1}, True{})) == Fl.Val.length(Fl.Val.odd{k1}) : Nat}, h)
    case Fl.Val.odd{+k1} Re.Place.fields{}:
      K.ff({Gc.Tree.count(Re.Val.tree(Fl.Val.odd{k1}, True{})) == Fl.Val.length(Fl.Val.odd{k1}) : Nat}, h)
    case Fl.Val.odd{+k1} Re.Place.value{}:
      K.ff({Gc.Tree.count(Re.Val.tree(Fl.Val.odd{k1}, True{})) == Fl.Val.length(Fl.Val.odd{k1}) : Nat}, l)
    case Fl.Val.fun{+f1, +vs1} Re.Place.held{}:
      K.ff({Gc.Tree.count(Re.Val.tree(Fl.Val.fun{f1, vs1}, True{})) == Fl.Val.length(Fl.Val.fun{f1, vs1}) : Nat}, h)
    case Fl.Val.fun{+f1, +vs1} Re.Place.fields{}:
      K.ff({Gc.Tree.count(Re.Val.tree(Fl.Val.fun{f1, vs1}, True{})) == Fl.Val.length(Fl.Val.fun{f1, vs1}) : Nat}, h)
    case Fl.Val.fun{+f1, +vs1} Re.Place.value{}:
      K.ff({Gc.Tree.count(Re.Val.tree(Fl.Val.fun{f1, vs1}, True{})) == Fl.Val.length(Fl.Val.fun{f1, vs1}) : Nat}, l)
    case Fl.Val.exp{+f1, +vs1} Re.Place.held{}:
      K.ff({Gc.Tree.count(Re.Val.tree(Fl.Val.exp{f1, vs1}, True{})) == Fl.Val.length(Fl.Val.exp{f1, vs1}) : Nat}, h)
    case Fl.Val.exp{+f1, +vs1} Re.Place.fields{}:
      K.ff({Gc.Tree.count(Re.Val.tree(Fl.Val.exp{f1, vs1}, True{})) == Fl.Val.length(Fl.Val.exp{f1, vs1}) : Nat}, h)
    case Fl.Val.exp{+f1, +vs1} Re.Place.value{}:
      K.ff({Gc.Tree.count(Re.Val.tree(Fl.Val.exp{f1, vs1}, True{})) == Fl.Val.length(Fl.Val.exp{f1, vs1}) : Nat}, l)

# a cell of the fields xs
def ctor.words(n: Nat, +k1: List<&2, Word(8n)>, +d: Bool, +xs: Gc.Tree, +r: Nat, c: {Gc.Tree.count(xs) == n : Nat}, e: {Gc.Tree.words(xs) == r : Nat}, none: Ss.T(Bool.or(Nat.is_lt(0n, n), Nat.is_eq(r, 0n)))) -> {Gc.Tree.words(Re.Ctor.tree(n, k1, d, xs)) == Nat.add(n, r) : Nat}:
  match n:
    case 0n:
      Equal.sym(Nat, r, 0n, K.eq.nat(r, 0n, none))
    case 1n+(+p):
      add.eq(Gc.Tree.count(xs), 1n+p, Gc.Tree.words(xs), r, c, e)

def fun.words(n: Nat, +f1: Nt.Fn, +xs: Gc.Tree, +r: Nat, c: {Gc.Tree.count(xs) == n : Nat}, e: {Gc.Tree.words(xs) == r : Nat}) -> {Gc.Tree.words(Re.Held.tree(n, Nt.Wd.fun{f1}, Nt.Cell.fun{}, f1, xs)) == Fs.Held.words(n, r) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, m => 1n+m, Nat.add(Gc.Tree.count(xs), Gc.Tree.words(xs)), Nat.add(1n+p, r), add.eq(Gc.Tree.count(xs), 1n+p, Gc.Tree.words(xs), r, c, e))

def exp.words(n: Nat, +f1: Nt.Fn, +xs: Gc.Tree, +r: Nat, c: {Gc.Tree.count(xs) == n : Nat}, e: {Gc.Tree.words(xs) == r : Nat}) -> {Gc.Tree.words(Re.Held.tree(n, Nt.Wd.exp{f1}, Nt.Cell.exp{}, f1, xs)) == Fs.Held.words(n, r) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, m => 1n+m, Nat.add(Gc.Tree.count(xs), Gc.Tree.words(xs)), Nat.add(1n+p, r), add.eq(Gc.Tree.count(xs), 1n+p, Gc.Tree.words(xs), r, c, e))

# fields with no field have no words
def none(vs: Fl.Val, h: Ss.T(Re.Val.is_good(vs, Re.Place.fields{}))) -> Ss.T(Bool.or(Nat.is_lt(0n, Fl.Val.length(vs)), Nat.is_eq(Fs.Val.words(vs, True{}), 0n))):
  match vs:
    case Fl.Val.con{_, _}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.lab{+k1}:
      K.ff(Ss.T(Bool.or(Nat.is_lt(0n, Fl.Val.length(Fl.Val.lab{k1})), Nat.is_eq(Fs.Val.words(Fl.Val.lab{k1}, True{}), 0n))), h)
    case Fl.Val.rfl{}:
      K.ff(Ss.T(Bool.or(Nat.is_lt(0n, Fl.Val.length(Fl.Val.rfl{})), Nat.is_eq(Fs.Val.words(Fl.Val.rfl{}, True{}), 0n))), h)
    case Fl.Val.opq{}:
      K.ff(Ss.T(Bool.or(Nat.is_lt(0n, Fl.Val.length(Fl.Val.opq{})), Nat.is_eq(Fs.Val.words(Fl.Val.opq{}, True{}), 0n))), h)
    case Fl.Val.tup{+q1, +a1, +b1}:
      K.ff(Ss.T(Bool.or(Nat.is_lt(0n, Fl.Val.length(Fl.Val.tup{q1, a1, b1})), Nat.is_eq(Fs.Val.words(Fl.Val.tup{q1, a1, b1}, True{}), 0n))), h)
    case Fl.Val.ctor{+k1, +vs1}:
      K.ff(Ss.T(Bool.or(Nat.is_lt(0n, Fl.Val.length(Fl.Val.ctor{k1, vs1})), Nat.is_eq(Fs.Val.words(Fl.Val.ctor{k1, vs1}, True{}), 0n))), h)
    case Fl.Val.nat{+n1}:
      K.ff(Ss.T(Bool.or(Nat.is_lt(0n, Fl.Val.length(Fl.Val.nat{n1})), Nat.is_eq(Fs.Val.words(Fl.Val.nat{n1}, True{}), 0n))), h)
    case Fl.Val.u32{+u1}:
      K.ff(Ss.T(Bool.or(Nat.is_lt(0n, Fl.Val.length(Fl.Val.u32{u1})), Nat.is_eq(Fs.Val.words(Fl.Val.u32{u1}, True{}), 0n))), h)
    case Fl.Val.word{+n1, +w1}:
      K.ff(Ss.T(Bool.or(Nat.is_lt(0n, Fl.Val.length(Fl.Val.word{n1, w1})), Nat.is_eq(Fs.Val.words(Fl.Val.word{n1, w1}, True{}), 0n))), h)
    case Fl.Val.odd{+k1}:
      K.ff(Ss.T(Bool.or(Nat.is_lt(0n, Fl.Val.length(Fl.Val.odd{k1})), Nat.is_eq(Fs.Val.words(Fl.Val.odd{k1}, True{}), 0n))), h)
    case Fl.Val.fun{+f1, +vs1}:
      K.ff(Ss.T(Bool.or(Nat.is_lt(0n, Fl.Val.length(Fl.Val.fun{f1, vs1})), Nat.is_eq(Fs.Val.words(Fl.Val.fun{f1, vs1}, True{}), 0n))), h)
    case Fl.Val.exp{+f1, +vs1}:
      K.ff(Ss.T(Bool.or(Nat.is_lt(0n, Fl.Val.length(Fl.Val.exp{f1, vs1})), Nat.is_eq(Fs.Val.words(Fl.Val.exp{f1, vs1}, True{}), 0n))), h)

def list.words(b: Fl.Val, +x: Gc.Tree, +y: Gc.Tree, +n: Nat, +r: Nat, e: {Gc.Tree.words(x) == n : Nat}, g: {Gc.Tree.words(y) == r : Nat}) -> {Gc.Tree.words(Re.List.tree(b, x, y)) == Fs.List.words(b, n, r) : Nat}:
  match b:
    case Fl.Val.nil{}:
      e
    case Fl.Val.lab{_}:
      Equal.cong(Nat, Nat, m => 2n+m, Gc.Tree.words(Re.Pair.trees(x, y)), Nat.add(n, r), pair.eq(x, y, n, r, e, g))
    case Fl.Val.rfl{}:
      Equal.cong(Nat, Nat, m => 2n+m, Gc.Tree.words(Re.Pair.trees(x, y)), Nat.add(n, r), pair.eq(x, y, n, r, e, g))
    case Fl.Val.opq{}:
      Equal.cong(Nat, Nat, m => 2n+m, Gc.Tree.words(Re.Pair.trees(x, y)), Nat.add(n, r), pair.eq(x, y, n, r, e, g))
    case Fl.Val.tup{_, _, _}:
      Equal.cong(Nat, Nat, m => 2n+m, Gc.Tree.words(Re.Pair.trees(x, y)), Nat.add(n, r), pair.eq(x, y, n, r, e, g))
    case Fl.Val.ctor{_, _}:
      Equal.cong(Nat, Nat, m => 2n+m, Gc.Tree.words(Re.Pair.trees(x, y)), Nat.add(n, r), pair.eq(x, y, n, r, e, g))
    case Fl.Val.nat{_}:
      Equal.cong(Nat, Nat, m => 2n+m, Gc.Tree.words(Re.Pair.trees(x, y)), Nat.add(n, r), pair.eq(x, y, n, r, e, g))
    case Fl.Val.u32{_}:
      Equal.cong(Nat, Nat, m => 2n+m, Gc.Tree.words(Re.Pair.trees(x, y)), Nat.add(n, r), pair.eq(x, y, n, r, e, g))
    case Fl.Val.word{_, _}:
      Equal.cong(Nat, Nat, m => 2n+m, Gc.Tree.words(Re.Pair.trees(x, y)), Nat.add(n, r), pair.eq(x, y, n, r, e, g))
    case Fl.Val.odd{_}:
      Equal.cong(Nat, Nat, m => 2n+m, Gc.Tree.words(Re.Pair.trees(x, y)), Nat.add(n, r), pair.eq(x, y, n, r, e, g))
    case Fl.Val.fun{_, _}:
      Equal.cong(Nat, Nat, m => 2n+m, Gc.Tree.words(Re.Pair.trees(x, y)), Nat.add(n, r), pair.eq(x, y, n, r, e, g))
    case Fl.Val.exp{_, _}:
      Equal.cong(Nat, Nat, m => 2n+m, Gc.Tree.words(Re.Pair.trees(x, y)), Nat.add(n, r), pair.eq(x, y, n, r, e, g))
    case Fl.Val.con{_, _}:
      Equal.cong(Nat, Nat, m => 2n+m, Gc.Tree.words(Re.Pair.trees(x, y)), Nat.add(n, r), pair.eq(x, y, n, r, e, g))

# LAW: the tree of a good value has the words that Flow counts
def words(v: Fl.Val, p: Re.Place, +h: Ss.T(Re.Val.is_good(v, p))) -> {Gc.Tree.words(Re.Val.tree(v, List.is(p))) == Fs.Val.words(v, List.is(p)) : Nat}:
  match v p:
    case Fl.Val.lab{+k1} Re.Place.value{}:
      {==}
    case Fl.Val.lab{+k1} Re.Place.held{}:
      K.ff({Gc.Tree.words(Re.Val.tree(Fl.Val.lab{k1}, True{})) == Fs.Val.words(Fl.Val.lab{k1}, True{}) : Nat}, h)
    case Fl.Val.lab{+k1} Re.Place.fields{}:
      K.ff({Gc.Tree.words(Re.Val.tree(Fl.Val.lab{k1}, True{})) == Fs.Val.words(Fl.Val.lab{k1}, True{}) : Nat}, h)
    case Fl.Val.rfl{} Re.Place.value{}:
      {==}
    case Fl.Val.rfl{} Re.Place.held{}:
      K.ff({Gc.Tree.words(Re.Val.tree(Fl.Val.rfl{}, True{})) == Fs.Val.words(Fl.Val.rfl{}, True{}) : Nat}, h)
    case Fl.Val.rfl{} Re.Place.fields{}:
      K.ff({Gc.Tree.words(Re.Val.tree(Fl.Val.rfl{}, True{})) == Fs.Val.words(Fl.Val.rfl{}, True{}) : Nat}, h)
    case Fl.Val.opq{} Re.Place.value{}:
      {==}
    case Fl.Val.opq{} Re.Place.held{}:
      K.ff({Gc.Tree.words(Re.Val.tree(Fl.Val.opq{}, True{})) == Fs.Val.words(Fl.Val.opq{}, True{}) : Nat}, h)
    case Fl.Val.opq{} Re.Place.fields{}:
      K.ff({Gc.Tree.words(Re.Val.tree(Fl.Val.opq{}, True{})) == Fs.Val.words(Fl.Val.opq{}, True{}) : Nat}, h)
    case Fl.Val.tup{+q1, +a1, +b1} Re.Place.value{}:
      Equal.cong(Nat, Nat, m => 2n+m, Gc.Tree.words(Re.Pair.trees(Re.Val.tree(a1, False{}), Re.Val.tree(b1, False{}))), Nat.add(Fs.Val.words(a1, False{}), Fs.Val.words(b1, False{})), pair.eq(Re.Val.tree(a1, False{}), Re.Val.tree(b1, False{}), Fs.Val.words(a1, False{}), Fs.Val.words(b1, False{}), words(a1, Re.Place.value{}, K.and.r(Fl.Val.is_term(a1) && Fl.Val.is_term(b1), Re.Val.is_good(a1, Re.Place.value{}), K.and.l(Fl.Val.is_term(a1) && Fl.Val.is_term(b1) && Re.Val.is_good(a1, Re.Place.value{}), Re.Val.is_good(b1, Re.Place.value{}), h))), words(b1, Re.Place.value{}, K.and.r(Fl.Val.is_term(a1) && Fl.Val.is_term(b1) && Re.Val.is_good(a1, Re.Place.value{}), Re.Val.is_good(b1, Re.Place.value{}), h))))
    case Fl.Val.tup{+q1, +a1, +b1} Re.Place.held{}:
      K.ff({Gc.Tree.words(Re.Val.tree(Fl.Val.tup{q1, a1, b1}, True{})) == Fs.Val.words(Fl.Val.tup{q1, a1, b1}, True{}) : Nat}, h)
    case Fl.Val.tup{+q1, +a1, +b1} Re.Place.fields{}:
      K.ff({Gc.Tree.words(Re.Val.tree(Fl.Val.tup{q1, a1, b1}, True{})) == Fs.Val.words(Fl.Val.tup{q1, a1, b1}, True{}) : Nat}, h)
    case Fl.Val.ctor{+k1, +vs1} Re.Place.value{}:
      ctor.words(Fl.Val.length(vs1), k1, Fl.Val.is_data(Fl.Val.ctor{k1, vs1}), Re.Val.tree(vs1, True{}), Fs.Val.words(vs1, True{}), count(vs1, Re.Place.fields{}, K.and.r(Nat.is_lt(Fl.Val.length(vs1), 16n), Re.Val.is_good(vs1, Re.Place.fields{}), h), {==}), words(vs1, Re.Place.fields{}, K.and.r(Nat.is_lt(Fl.Val.length(vs1), 16n), Re.Val.is_good(vs1, Re.Place.fields{}), h)), none(vs1, K.and.r(Nat.is_lt(Fl.Val.length(vs1), 16n), Re.Val.is_good(vs1, Re.Place.fields{}), h)))
    case Fl.Val.ctor{+k1, +vs1} Re.Place.held{}:
      K.ff({Gc.Tree.words(Re.Val.tree(Fl.Val.ctor{k1, vs1}, True{})) == Fs.Val.words(Fl.Val.ctor{k1, vs1}, True{}) : Nat}, h)
    case Fl.Val.ctor{+k1, +vs1} Re.Place.fields{}:
      K.ff({Gc.Tree.words(Re.Val.tree(Fl.Val.ctor{k1, vs1}, True{})) == Fs.Val.words(Fl.Val.ctor{k1, vs1}, True{}) : Nat}, h)
    case Fl.Val.nat{+n1} Re.Place.value{}:
      (%Equal.sym(Bool, Nt.Nat.fits(n1), True{}, h) : {0n == Fs.Nat.words(_, n1) : Nat}; {==})
    case Fl.Val.nat{+n1} Re.Place.held{}:
      K.ff({Gc.Tree.words(Re.Val.tree(Fl.Val.nat{n1}, True{})) == Fs.Val.words(Fl.Val.nat{n1}, True{}) : Nat}, h)
    case Fl.Val.nat{+n1} Re.Place.fields{}:
      K.ff({Gc.Tree.words(Re.Val.tree(Fl.Val.nat{n1}, True{})) == Fs.Val.words(Fl.Val.nat{n1}, True{}) : Nat}, h)
    case Fl.Val.u32{+u1} Re.Place.value{}:
      {==}
    case Fl.Val.u32{+u1} Re.Place.held{}:
      K.ff({Gc.Tree.words(Re.Val.tree(Fl.Val.u32{u1}, True{})) == Fs.Val.words(Fl.Val.u32{u1}, True{}) : Nat}, h)
    case Fl.Val.u32{+u1} Re.Place.fields{}:
      K.ff({Gc.Tree.words(Re.Val.tree(Fl.Val.u32{u1}, True{})) == Fs.Val.words(Fl.Val.u32{u1}, True{}) : Nat}, h)
    case Fl.Val.word{+n1, +w1} Re.Place.value{}:
      {==}
    case Fl.Val.word{+n1, +w1} Re.Place.held{}:
      K.ff({Gc.Tree.words(Re.Val.tree(Fl.Val.word{n1, w1}, True{})) == Fs.Val.words(Fl.Val.word{n1, w1}, True{}) : Nat}, h)
    case Fl.Val.word{+n1, +w1} Re.Place.fields{}:
      K.ff({Gc.Tree.words(Re.Val.tree(Fl.Val.word{n1, w1}, True{})) == Fs.Val.words(Fl.Val.word{n1, w1}, True{}) : Nat}, h)
    case Fl.Val.odd{+k1} Re.Place.value{}:
      {==}
    case Fl.Val.odd{+k1} Re.Place.held{}:
      K.ff({Gc.Tree.words(Re.Val.tree(Fl.Val.odd{k1}, True{})) == Fs.Val.words(Fl.Val.odd{k1}, True{}) : Nat}, h)
    case Fl.Val.odd{+k1} Re.Place.fields{}:
      K.ff({Gc.Tree.words(Re.Val.tree(Fl.Val.odd{k1}, True{})) == Fs.Val.words(Fl.Val.odd{k1}, True{}) : Nat}, h)
    case Fl.Val.fun{+f1, +vs1} Re.Place.value{}:
      fun.words(Fl.Val.length(vs1), f1, Re.Val.tree(vs1, True{}), Fs.Val.words(vs1, True{}), count(vs1, Re.Place.held{}, h, {==}), words(vs1, Re.Place.held{}, h))
    case Fl.Val.fun{+f1, +vs1} Re.Place.held{}:
      K.ff({Gc.Tree.words(Re.Val.tree(Fl.Val.fun{f1, vs1}, True{})) == Fs.Val.words(Fl.Val.fun{f1, vs1}, True{}) : Nat}, h)
    case Fl.Val.fun{+f1, +vs1} Re.Place.fields{}:
      K.ff({Gc.Tree.words(Re.Val.tree(Fl.Val.fun{f1, vs1}, True{})) == Fs.Val.words(Fl.Val.fun{f1, vs1}, True{}) : Nat}, h)
    case Fl.Val.exp{+f1, +vs1} Re.Place.value{}:
      exp.words(Fl.Val.length(vs1), f1, Re.Val.tree(vs1, True{}), Fs.Val.words(vs1, True{}), count(vs1, Re.Place.held{}, h, {==}), words(vs1, Re.Place.held{}, h))
    case Fl.Val.exp{+f1, +vs1} Re.Place.held{}:
      K.ff({Gc.Tree.words(Re.Val.tree(Fl.Val.exp{f1, vs1}, True{})) == Fs.Val.words(Fl.Val.exp{f1, vs1}, True{}) : Nat}, h)
    case Fl.Val.exp{+f1, +vs1} Re.Place.fields{}:
      K.ff({Gc.Tree.words(Re.Val.tree(Fl.Val.exp{f1, vs1}, True{})) == Fs.Val.words(Fl.Val.exp{f1, vs1}, True{}) : Nat}, h)
    case Fl.Val.nil{} Re.Place.value{}:
      {==}
    case Fl.Val.nil{} Re.Place.held{}:
      {==}
    case Fl.Val.nil{} Re.Place.fields{}:
      {==}
    case Fl.Val.con{+a1, +b1} Re.Place.value{}:
      list.words(b1, Re.Val.tree(a1, False{}), Re.Val.tree(b1, False{}), Fs.Val.words(a1, False{}), Fs.Val.words(b1, False{}), words(a1, Re.Place.value{}, K.and.r(Fl.Val.is_term(a1), Re.Val.is_good(a1, Re.Place.value{}), K.and.l(Fl.Val.is_term(a1) && Re.Val.is_good(a1, Re.Place.value{}), Re.Val.is_good(b1, Re.Place.value{}), h))), words(b1, Re.Place.value{}, K.and.r(Fl.Val.is_term(a1) && Re.Val.is_good(a1, Re.Place.value{}), Re.Val.is_good(b1, Re.Place.value{}), h)))
    case Fl.Val.con{+a1, +b1} Re.Place.held{}:
      add.eq(Gc.Tree.words(Re.Val.tree(a1, False{})), Fs.Val.words(a1, False{}), Gc.Tree.words(Re.Val.tree(b1, True{})), Fs.Val.words(b1, True{}), words(a1, Re.Place.value{}, K.and.l(Re.Val.is_good(a1, Re.Place.value{}), Re.Val.is_good(b1, Re.Place.held{}), h)), words(b1, Re.Place.held{}, K.and.r(Re.Val.is_good(a1, Re.Place.value{}), Re.Val.is_good(b1, Re.Place.held{}), h)))
    case Fl.Val.con{+a1, +b1} Re.Place.fields{}:
      add.eq(Gc.Tree.words(Re.Val.tree(a1, False{})), Fs.Val.words(a1, False{}), Gc.Tree.words(Re.Val.tree(b1, True{})), Fs.Val.words(b1, True{}), words(a1, Re.Place.value{}, K.and.r(Fl.Val.is_term(a1), Re.Val.is_good(a1, Re.Place.value{}), K.and.l(Fl.Val.is_term(a1) && Re.Val.is_good(a1, Re.Place.value{}), Re.Val.is_good(b1, Re.Place.fields{}), h))), words(b1, Re.Place.fields{}, K.and.r(Fl.Val.is_term(a1) && Re.Val.is_good(a1, Re.Place.value{}), Re.Val.is_good(b1, Re.Place.fields{}), h)))
