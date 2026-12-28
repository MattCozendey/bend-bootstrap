# selection: the words of a call are those that Flow counts
# =========================================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/gc_lin.bend as L
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_round.bend as Rd
import ./sim_meet.bend as Mt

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

# the same for one value, and for a list
def value(+v: Fl.Val, h: Ss.T(Re.Val.is_good(v, Re.Place.value{}))) -> {Gc.Tree.words(Re.Tree.of(v)) == Fs.Val.words(v, False{}) : Nat}:
  words(v, Re.Place.value{}, h)

def held(+vs: Fl.Val, h: Ss.T(Re.Val.is_good(vs, Re.Place.held{}))) -> {Gc.Tree.words(Re.Val.tree(vs, True{})) == Fs.Val.words(vs, True{}) : Nat}:
  words(vs, Re.Place.held{}, h)

# Frames
# ------

def frame.sum(+x: Gc.Tree, +y: Gc.Tree, +l: Nat, +w: Nat, +f: Nat, c: {Gc.Tree.count(y) == l : Nat}, e: {Gc.Tree.words(y) == w : Nat}, g: {Gc.Tree.words(x) == 2n+f : Nat}) ->
  {Nat.add(2n+Gc.Tree.count(y), Nat.add(Gc.Tree.words(x), Gc.Tree.words(y))) == 4n+Nat.add(Nat.add(l, w), f) : Nat}:
  %Equal.sym(Nat, Gc.Tree.count(y), l, c) : {Nat.add(2n+_, Nat.add(Gc.Tree.words(x), Gc.Tree.words(y))) == 4n+Nat.add(Nat.add(l, w), f) : Nat}
  %Equal.sym(Nat, Gc.Tree.words(y), w, e) : {Nat.add(2n+l, Nat.add(Gc.Tree.words(x), _)) == 4n+Nat.add(Nat.add(l, w), f) : Nat}
  %Equal.sym(Nat, Gc.Tree.words(x), 2n+f, g) : {Nat.add(2n+l, Nat.add(_, w)) == 4n+Nat.add(Nat.add(l, w), f) : Nat}
  L.ring([l, w, f], L.P{L.P{L.C{2n}, L.V{0n}}, L.P{L.P{L.C{2n}, L.V{2n}}, L.V{1n}}}, L.P{L.C{4n}, L.P{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}}, {==}, {==})

# LAW: the frames of a run have the words that Flow counts, and the bottom frame has two more
def frames(fs: List<&2, Fl.Frame>, +h: Ss.T(Re.Frames.are_good(fs))) -> {Gc.Tree.words(Re.Frames.tree(fs)) == 2n+Fs.Frames.words(fs) : Nat}:
  match fs:
    case Nil{}:
      {==}
    case Con{Fl.Frame{+f, +vs}, +rest}:
      +hv = K.and.l(Re.Val.is_good(vs, Re.Place.held{}), Re.Frames.are_good(rest), h)
      frame.sum(Re.Frames.tree(rest), Re.Val.tree(vs, True{}), Fl.Val.length(vs), Fs.Val.words(vs, True{}), Fs.Frames.words(rest), count(vs, Re.Place.held{}, hv, {==}), held(vs, hv), frames(rest, K.and.r(Re.Val.is_good(vs, Re.Place.held{}), Re.Frames.are_good(rest), h)))

# Calls
# -----

# w words and the frames f
def two(+x: Gc.Tree, +y: Gc.Tree, +w: Nat, +f: Nat, e: {Gc.Tree.words(x) == w : Nat}, g: {Gc.Tree.words(y) == 2n+f : Nat}) -> Gc.Le(Gc.Tree.words(Re.Pair.trees(x, y)), 2n+Nat.add(w, f)):
  %Equal.sym(Nat, Gc.Tree.words(x), w, e) : Gc.Le(Nat.add(_, Nat.add(Gc.Tree.words(y), 0n)), 2n+Nat.add(w, f))
  %Equal.sym(Nat, Gc.Tree.words(y), 2n+f, g) : Gc.Le(Nat.add(w, Nat.add(_, 0n)), 2n+Nat.add(w, f))
  L.lin([w, f], L.P{L.V{0n}, L.P{L.P{L.C{2n}, L.V{1n}}, L.C{0n}}}, L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, Nil{}, Unit{}, {==})

def three(+x: Gc.Tree, +y: Gc.Tree, +z: Gc.Tree, +w: Nat, +v: Nat, +f: Nat, e: {Gc.Tree.words(x) == w : Nat}, e2: {Gc.Tree.words(y) == v : Nat}, g: Gc.Le(Gc.Tree.words(z), 2n+f)) -> Gc.Le(Gc.Tree.words(Gc.Tree.con{x, Gc.Tree.con{y, z}}), 2n+Nat.add(Nat.add(w, v), f)):
  %Equal.sym(Nat, Gc.Tree.words(x), w, e) : Gc.Le(Nat.add(_, Nat.add(Gc.Tree.words(y), Gc.Tree.words(z))), 2n+Nat.add(Nat.add(w, v), f))
  %Equal.sym(Nat, Gc.Tree.words(y), v, e2) : Gc.Le(Nat.add(w, Nat.add(_, Gc.Tree.words(z))), 2n+Nat.add(Nat.add(w, v), f))
  L.lin([w, v, Gc.Tree.words(z), f], L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, L.P{L.C{2n}, L.P{L.P{L.V{0n}, L.V{1n}}, L.V{3n}}}, [L.F{L.V{2n}, L.P{L.C{2n}, L.V{3n}}}], (g, Unit{}), {==})

def one(+y: Gc.Tree, +f: Nat, g: {Gc.Tree.words(y) == 2n+f : Nat}) -> Gc.Le(Gc.Tree.words(Gc.Tree.con{y, Gc.Tree.nil{}}), 2n+f):
  %Equal.sym(Nat, Gc.Tree.words(y), 2n+f, g) : Gc.Le(Nat.add(_, 0n), 2n+f)
  L.lin([f], L.P{L.P{L.C{2n}, L.V{0n}}, L.C{0n}}, L.P{L.C{2n}, L.V{0n}}, Nil{}, Unit{}, {==})

def flag(d: Bool, +y: Gc.Tree, +f: Nat, g: {Gc.Tree.words(y) == 2n+f : Nat}) -> Gc.Le(Gc.Tree.words(Re.Flag.trees(d, y)), 2n+f):
  match d:
    case False{}:
      one(y, f, g)
    case True{}:
      one(y, f, g)

def give.done(+v: Fl.Val, good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{}))) -> Gc.Le(Rd.Call.words(Ss.Call.done{v}), 2n+Nat.add(Fs.Val.words(v, False{}), 0n)):
  two(Re.Tree.of(v), Re.Frames.tree(Nil{}), Fs.Val.words(v, False{}), 0n, value(v, K.and.r(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), good)), {==})

def give.frame(+v: Fl.Val, +f: Nt.Fn, +hs: Fl.Val, +rest: List<&2, Fl.Frame>, +good: Ss.T(Ss.Call.is_good(Ss.Call.block{f, Fl.Way.frame{}, Fl.Val.con{v, hs}, rest}))) ->
  Gc.Le(Rd.Call.words(Ss.Call.block{f, Fl.Way.frame{}, Fl.Val.con{v, hs}, rest}), 2n+Nat.add(Fs.Val.words(v, False{}), Fs.Frames.words(Con{Fl.Frame{f, hs}, rest}))):
  +hv = K.and.r(Ss.Way.suits(Fl.Way.frame{}, Fl.Val.con{v, hs}), Re.Val.is_good(Fl.Val.con{v, hs}, Re.Place.held{}), K.and.l(Ss.Way.suits(Fl.Way.frame{}, Fl.Val.con{v, hs}) && Re.Val.is_good(Fl.Val.con{v, hs}, Re.Place.held{}), Re.Frames.are_good(rest), good))
  +hf = K.and.r(Ss.Way.suits(Fl.Way.frame{}, Fl.Val.con{v, hs}) && Re.Val.is_good(Fl.Val.con{v, hs}, Re.Place.held{}), Re.Frames.are_good(rest), good)
  two(Re.Tree.of(v), Re.Frames.tree(Con{Fl.Frame{f, hs}, rest}), Fs.Val.words(v, False{}), Fs.Frames.words(Con{Fl.Frame{f, hs}, rest}), value(v, K.and.l(Re.Val.is_good(v, Re.Place.value{}), Re.Val.is_good(hs, Re.Place.held{}), hv)),
    frames(Con{Fl.Frame{f, hs}, rest}, K.and.i(Re.Val.is_good(hs, Re.Place.held{}), Re.Frames.are_good(rest), K.and.r(Re.Val.is_good(v, Re.Place.value{}), Re.Val.is_good(hs, Re.Place.held{}), hv), hf)))

def give(v: Fl.Val, fs: List<&2, Fl.Frame>, +good: Ss.T(Ss.Call.is_good(Ss.Give.call(v, fs)))) -> Gc.Le(Rd.Call.words(Ss.Give.call(v, fs)), 2n+Nat.add(Fs.Val.words(v, False{}), Fs.Frames.words(fs))):
  match fs:
    case Nil{}:
      give.done(v, good)
    case Con{Fl.Frame{+f, +hs}, +rest}:
      give.frame(v, f, hs, rest, good)

def eval(+v: Fl.Val, +fs: List<&2, Fl.Frame>, +good: Ss.T(Ss.Call.is_good(Ss.Call.eval{v, fs}))) -> Gc.Le(Rd.Call.words(Ss.Call.eval{v, fs}), 2n+Nat.add(Fs.Val.words(v, False{}), Fs.Frames.words(fs))):
  two(Re.Tree.of(v), Re.Frames.tree(fs), Fs.Val.words(v, False{}), Fs.Frames.words(fs), value(v, K.and.r(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), K.and.l(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{}), Re.Frames.are_good(fs), good))), frames(fs, K.and.r(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{}), Re.Frames.are_good(fs), good)))

def exp(+f: Nt.Fn, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +good: Ss.T(Ss.Call.is_good(Ss.Call.block{f, Fl.Way.exp{}, vs, fs}))) -> Gc.Le(Rd.Call.words(Ss.Call.block{f, Fl.Way.exp{}, vs, fs}), 2n+Nat.add(Fs.Val.words(Fl.Val.exp{f, vs}, False{}), Fs.Frames.words(fs))):
  two(Re.Tree.of(Fl.Val.exp{f, vs}), Re.Frames.tree(fs), Fs.Val.words(Fl.Val.exp{f, vs}, False{}), Fs.Frames.words(fs), value(Fl.Val.exp{f, vs}, K.and.r(Ss.Way.suits(Fl.Way.exp{}, vs), Re.Val.is_good(vs, Re.Place.held{}), K.and.l(Ss.Way.suits(Fl.Way.exp{}, vs) && Re.Val.is_good(vs, Re.Place.held{}), Re.Frames.are_good(fs), good))), frames(fs, K.and.r(Ss.Way.suits(Fl.Way.exp{}, vs) && Re.Val.is_good(vs, Re.Place.held{}), Re.Frames.are_good(fs), good)))

def fun(+d: Bool, +f: Nt.Fn, +cs: Fl.Val, +x: Fl.Val, +fs: List<&2, Fl.Frame>, +good: Ss.T(Ss.Call.is_good(Ss.Call.block{f, Fl.Way.fun{d}, Fl.Val.con{x, cs}, fs}))) ->
  Gc.Le(Rd.Call.words(Ss.Call.block{f, Fl.Way.fun{d}, Fl.Val.con{x, cs}, fs}), 2n+Nat.add(Nat.add(Fs.Val.words(Fl.Val.fun{f, cs}, False{}), Fs.Val.words(x, False{})), Fs.Frames.words(fs))):
  +hv = K.and.r(Ss.Way.suits(Fl.Way.fun{d}, Fl.Val.con{x, cs}), Re.Val.is_good(Fl.Val.con{x, cs}, Re.Place.held{}), K.and.l(Ss.Way.suits(Fl.Way.fun{d}, Fl.Val.con{x, cs}) && Re.Val.is_good(Fl.Val.con{x, cs}, Re.Place.held{}), Re.Frames.are_good(fs), good))
  three(Re.Tree.of(Fl.Val.fun{f, cs}), Re.Tree.of(x), Re.Flag.trees(d, Re.Frames.tree(fs)), Fs.Val.words(Fl.Val.fun{f, cs}, False{}), Fs.Val.words(x, False{}), Fs.Frames.words(fs), value(Fl.Val.fun{f, cs}, K.and.r(Re.Val.is_good(x, Re.Place.value{}), Re.Val.is_good(cs, Re.Place.held{}), hv)),
    value(x, K.and.l(Re.Val.is_good(x, Re.Place.value{}), Re.Val.is_good(cs, Re.Place.held{}), hv)), flag(d, Re.Frames.tree(fs), Fs.Frames.words(fs), frames(fs, K.and.r(Ss.Way.suits(Fl.Way.fun{d}, Fl.Val.con{x, cs}) && Re.Val.is_good(Fl.Val.con{x, cs}, Re.Place.held{}), Re.Frames.are_good(fs), good))))

def apply(+t: Bool, +f: Fl.Val, +p: Fl.Val, +fs: List<&2, Fl.Frame>, +good: Ss.T(Ss.Call.is_good(Ss.Call.apply{t, f, p, fs}))) -> Gc.Le(Rd.Call.words(Ss.Call.apply{t, f, p, fs}), 2n+Nat.add(Nat.add(Fs.Val.words(f, False{}), Fs.Val.words(p, False{})), Fs.Frames.words(fs))):
  three(Re.Tree.of(f), Re.Tree.of(p), Gc.Tree.con{Re.Frames.tree(fs), Gc.Tree.nil{}}, Fs.Val.words(f, False{}), Fs.Val.words(p, False{}), Fs.Frames.words(fs),
    value(f, K.and.r(Fl.Val.is_term(f), Re.Val.is_good(f, Re.Place.value{}), K.and.l(Fl.Val.is_term(f) && Re.Val.is_good(f, Re.Place.value{}), Re.Val.is_good(p, Re.Place.value{}), K.and.l(Fl.Val.is_term(f) && Re.Val.is_good(f, Re.Place.value{}) && Re.Val.is_good(p, Re.Place.value{}), Re.Frames.are_good(fs), good)))),
    value(p, K.and.r(Fl.Val.is_term(f) && Re.Val.is_good(f, Re.Place.value{}), Re.Val.is_good(p, Re.Place.value{}), K.and.l(Fl.Val.is_term(f) && Re.Val.is_good(f, Re.Place.value{}) && Re.Val.is_good(p, Re.Place.value{}), Re.Frames.are_good(fs), good))), one(Re.Frames.tree(fs), Fs.Frames.words(fs), frames(fs, K.and.r(Fl.Val.is_term(f) && Re.Val.is_good(f, Re.Place.value{}) && Re.Val.is_good(p, Re.Place.value{}), Re.Frames.are_good(fs), good))))

def append(vs: Fl.Val, +z: Gc.Tree, +h: Ss.T(Re.Val.is_good(vs, Re.Place.held{}))) -> {Gc.Tree.words(Re.Trees.append(Re.Val.tree(vs, True{}), z)) == Nat.add(Fs.Val.words(vs, True{}), Gc.Tree.words(z)) : Nat}:
  match vs:
    case Fl.Val.con{+a, +b}:
      +ha = K.and.l(Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.held{}), h)
      +hb = K.and.r(Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.held{}), h)
      Equal.trans(Nat, Nat.add(Gc.Tree.words(Re.Tree.of(a)), Gc.Tree.words(Re.Trees.append(Re.Val.tree(b, True{}), z))), Nat.add(Fs.Val.words(a, False{}), Nat.add(Fs.Val.words(b, True{}), Gc.Tree.words(z))), Nat.add(Nat.add(Fs.Val.words(a, False{}), Fs.Val.words(b, True{})), Gc.Tree.words(z)),
        add.eq(Gc.Tree.words(Re.Tree.of(a)), Fs.Val.words(a, False{}), Gc.Tree.words(Re.Trees.append(Re.Val.tree(b, True{}), z)), Nat.add(Fs.Val.words(b, True{}), Gc.Tree.words(z)), value(a, ha), append(b, z, hb)), Equal.sym(Nat, Nat.add(Nat.add(Fs.Val.words(a, False{}), Fs.Val.words(b, True{})), Gc.Tree.words(z)), Nat.add(Fs.Val.words(a, False{}), Nat.add(Fs.Val.words(b, True{}), Gc.Tree.words(z))), K.add.assoc(Fs.Val.words(a, False{}), Fs.Val.words(b, True{}), Gc.Tree.words(z))))
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.lab{+k1}:
      K.ff({Gc.Tree.words(Re.Trees.append(Re.Val.tree(Fl.Val.lab{k1}, True{}), z)) == Nat.add(Fs.Val.words(Fl.Val.lab{k1}, True{}), Gc.Tree.words(z)) : Nat}, h)
    case Fl.Val.rfl{}:
      K.ff({Gc.Tree.words(Re.Trees.append(Re.Val.tree(Fl.Val.rfl{}, True{}), z)) == Nat.add(Fs.Val.words(Fl.Val.rfl{}, True{}), Gc.Tree.words(z)) : Nat}, h)
    case Fl.Val.opq{}:
      K.ff({Gc.Tree.words(Re.Trees.append(Re.Val.tree(Fl.Val.opq{}, True{}), z)) == Nat.add(Fs.Val.words(Fl.Val.opq{}, True{}), Gc.Tree.words(z)) : Nat}, h)
    case Fl.Val.tup{+q1, +a1, +b1}:
      K.ff({Gc.Tree.words(Re.Trees.append(Re.Val.tree(Fl.Val.tup{q1, a1, b1}, True{}), z)) == Nat.add(Fs.Val.words(Fl.Val.tup{q1, a1, b1}, True{}), Gc.Tree.words(z)) : Nat}, h)
    case Fl.Val.ctor{+k1, +vs1}:
      K.ff({Gc.Tree.words(Re.Trees.append(Re.Val.tree(Fl.Val.ctor{k1, vs1}, True{}), z)) == Nat.add(Fs.Val.words(Fl.Val.ctor{k1, vs1}, True{}), Gc.Tree.words(z)) : Nat}, h)
    case Fl.Val.nat{+n1}:
      K.ff({Gc.Tree.words(Re.Trees.append(Re.Val.tree(Fl.Val.nat{n1}, True{}), z)) == Nat.add(Fs.Val.words(Fl.Val.nat{n1}, True{}), Gc.Tree.words(z)) : Nat}, h)
    case Fl.Val.u32{+u1}:
      K.ff({Gc.Tree.words(Re.Trees.append(Re.Val.tree(Fl.Val.u32{u1}, True{}), z)) == Nat.add(Fs.Val.words(Fl.Val.u32{u1}, True{}), Gc.Tree.words(z)) : Nat}, h)
    case Fl.Val.word{+n1, +w1}:
      K.ff({Gc.Tree.words(Re.Trees.append(Re.Val.tree(Fl.Val.word{n1, w1}, True{}), z)) == Nat.add(Fs.Val.words(Fl.Val.word{n1, w1}, True{}), Gc.Tree.words(z)) : Nat}, h)
    case Fl.Val.odd{+k1}:
      K.ff({Gc.Tree.words(Re.Trees.append(Re.Val.tree(Fl.Val.odd{k1}, True{}), z)) == Nat.add(Fs.Val.words(Fl.Val.odd{k1}, True{}), Gc.Tree.words(z)) : Nat}, h)
    case Fl.Val.fun{+f1, +vs1}:
      K.ff({Gc.Tree.words(Re.Trees.append(Re.Val.tree(Fl.Val.fun{f1, vs1}, True{}), z)) == Nat.add(Fs.Val.words(Fl.Val.fun{f1, vs1}, True{}), Gc.Tree.words(z)) : Nat}, h)
    case Fl.Val.exp{+f1, +vs1}:
      K.ff({Gc.Tree.words(Re.Trees.append(Re.Val.tree(Fl.Val.exp{f1, vs1}, True{}), z)) == Nat.add(Fs.Val.words(Fl.Val.exp{f1, vs1}, True{}), Gc.Tree.words(z)) : Nat}, h)

def run.sum(+a: Nat, +w: Nat, +b: Nat, +f: Nat, e: {a == Nat.add(w, b) : Nat}, g: Gc.Le(b, 2n+f)) -> Gc.Le(a, 2n+Nat.add(w, f)):
  %Equal.sym(Nat, a, Nat.add(w, b), e) : Gc.Le(_, 2n+Nat.add(w, f))
  L.lin([w, b, f], L.P{L.V{0n}, L.V{1n}}, L.P{L.C{2n}, L.P{L.V{0n}, L.V{2n}}}, [L.F{L.V{1n}, L.P{L.C{2n}, L.V{2n}}}], (g, Unit{}), {==})

def run(+f: Nt.Fn, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +good: Ss.T(Ss.Call.is_good(Ss.Call.block{f, Fl.Way.run{}, vs, fs}))) -> Gc.Le(Rd.Call.words(Ss.Call.block{f, Fl.Way.run{}, vs, fs}), 2n+Nat.add(Fs.Val.words(vs, True{}), Fs.Frames.words(fs))):
  +z = {Gc.Tree.con{Re.Frames.tree(fs), Gc.Tree.nil{}} : Gc.Tree}
  run.sum(Rd.Call.words(Ss.Call.block{f, Fl.Way.run{}, vs, fs}), Fs.Val.words(vs, True{}), Gc.Tree.words(z), Fs.Frames.words(fs), append(vs, z, K.and.r(Ss.Way.suits(Fl.Way.run{}, vs), Re.Val.is_good(vs, Re.Place.held{}), K.and.l(Ss.Way.suits(Fl.Way.run{}, vs) && Re.Val.is_good(vs, Re.Place.held{}), Re.Frames.are_good(fs), good))), one(Re.Frames.tree(fs), Fs.Frames.words(fs), frames(fs, K.and.r(Ss.Way.suits(Fl.Way.run{}, vs) && Re.Val.is_good(vs, Re.Place.held{}), Re.Frames.are_good(fs), good))))

# The call that ends a block
# --------------------------

def good.as(+a: Ss.Call, +d: Ss.Call, e: {a == d : Ss.Call}, good: Ss.T(Ss.Call.is_good(d))) -> Ss.T(Ss.Call.is_good(a)):
  %Equal.sym(Ss.Call, a, d, e) : Ss.T(Ss.Call.is_good(_))
  good

def eval.call(b: Bool, v: Fl.Val, +fs: List<&2, Fl.Frame>, +good: Ss.T(Ss.Call.is_good(Ss.Eval.call(b, v, fs)))) -> Gc.Le(Rd.Call.words(Ss.Eval.call(b, v, fs)), 2n+Nat.add(Fs.Val.words(v, False{}), Fs.Frames.words(fs))):
  match b v:
    case True{} +v0:
      give(v0, fs, good)
    case False{} Fl.Val.lab{+k1}:
      eval(Fl.Val.lab{k1}, fs, good)
    case False{} Fl.Val.rfl{}:
      eval(Fl.Val.rfl{}, fs, good)
    case False{} Fl.Val.opq{}:
      eval(Fl.Val.opq{}, fs, good)
    case False{} Fl.Val.tup{+q1, +a1, +b1}:
      eval(Fl.Val.tup{q1, a1, b1}, fs, good)
    case False{} Fl.Val.ctor{+k1, +vs1}:
      eval(Fl.Val.ctor{k1, vs1}, fs, good)
    case False{} Fl.Val.nat{+n1}:
      eval(Fl.Val.nat{n1}, fs, good)
    case False{} Fl.Val.u32{+u1}:
      eval(Fl.Val.u32{u1}, fs, good)
    case False{} Fl.Val.word{+n1, +w1}:
      eval(Fl.Val.word{n1, w1}, fs, good)
    case False{} Fl.Val.odd{+k1}:
      eval(Fl.Val.odd{k1}, fs, good)
    case False{} Fl.Val.fun{+f1, +vs1}:
      eval(Fl.Val.fun{f1, vs1}, fs, good)
    case False{} Fl.Val.exp{+f1, +vs1}:
      exp(f1, vs1, fs, good)
    case False{} Fl.Val.nil{}:
      eval(Fl.Val.nil{}, fs, good)
    case False{} Fl.Val.con{+a1, +b1}:
      eval(Fl.Val.con{a1, b1}, fs, good)

def ret.of(m: Maybe<&2, Fl.Val>, +fs: List<&2, Fl.Frame>, +d: Ss.Call, +e: {Maybe.map(&2, Fl.Val, Ss.Call, v => Ss.Give.call(v, fs), m) == Some{d} : Maybe<&2, Ss.Call>}, +good: Ss.T(Ss.Call.is_good(d))) -> Gc.Le(Rd.Call.words(d), 2n+Nat.add(Fs.Maybe.words(m, False{}), Fs.Frames.words(fs))):
  match m:
    case Some{+v}:
      %K.some.inj(Ss.Call, Ss.Give.call(v, fs), d, e) : Gc.Le(Rd.Call.words(_), 2n+Nat.add(Fs.Val.words(v, False{}), Fs.Frames.words(fs)))
      give(v, fs, good.as(Ss.Give.call(v, fs), d, K.some.inj(Ss.Call, Ss.Give.call(v, fs), d, e), good))
    case None{}:
      K.none.some(Ss.Call, Gc.Le(Rd.Call.words(d), 2n+Nat.add(0n, Fs.Frames.words(fs))), d, e)

def eval.of(m: Maybe<&2, Fl.Val>, +fs: List<&2, Fl.Frame>, +d: Ss.Call, +e: {Maybe.map(&2, Fl.Val, Ss.Call, +v => Ss.Eval.call(Fl.Val.is_data(v), v, fs), m) == Some{d} : Maybe<&2, Ss.Call>}, +good: Ss.T(Ss.Call.is_good(d))) -> Gc.Le(Rd.Call.words(d), 2n+Nat.add(Fs.Maybe.words(m, False{}), Fs.Frames.words(fs))):
  match m:
    case Some{+v}:
      %K.some.inj(Ss.Call, Ss.Eval.call(Fl.Val.is_data(v), v, fs), d, e) : Gc.Le(Rd.Call.words(_), 2n+Nat.add(Fs.Val.words(v, False{}), Fs.Frames.words(fs)))
      eval.call(Fl.Val.is_data(v), v, fs, good.as(Ss.Eval.call(Fl.Val.is_data(v), v, fs), d, K.some.inj(Ss.Call, Ss.Eval.call(Fl.Val.is_data(v), v, fs), d, e), good))
    case None{}:
      K.none.some(Ss.Call, Gc.Le(Rd.Call.words(d), 2n+Nat.add(0n, Fs.Frames.words(fs))), d, e)

def jump.of(m: Maybe<&2, Fl.Val>, +f: Nt.Fn, +fs: List<&2, Fl.Frame>, +d: Ss.Call, +e: {Maybe.map(&2, Fl.Val, Ss.Call, vs => Ss.Call.block{f, Fl.Way.run{}, vs, fs}, m) == Some{d} : Maybe<&2, Ss.Call>}, +good: Ss.T(Ss.Call.is_good(d))) -> Gc.Le(Rd.Call.words(d), 2n+Nat.add(Fs.Maybe.words(m, True{}), Fs.Frames.words(fs))):
  match m:
    case Some{+v}:
      %K.some.inj(Ss.Call, Ss.Call.block{f, Fl.Way.run{}, v, fs}, d, e) : Gc.Le(Rd.Call.words(_), 2n+Nat.add(Fs.Val.words(v, True{}), Fs.Frames.words(fs)))
      run(f, v, fs, good.as(Ss.Call.block{f, Fl.Way.run{}, v, fs}, d, K.some.inj(Ss.Call, Ss.Call.block{f, Fl.Way.run{}, v, fs}, d, e), good))
    case None{}:
      K.none.some(Ss.Call, Gc.Le(Rd.Call.words(d), 2n+Nat.add(0n, Fs.Frames.words(fs))), d, e)

def apply.of(m1: Maybe<&2, Fl.Val>, m2: Maybe<&2, Fl.Val>, +t: Bool, +fs: List<&2, Fl.Frame>, +d: Ss.Call, +e: {Maybe.bind(&2, Fl.Val, Ss.Call, m1, g => Maybe.map(&2, Fl.Val, Ss.Call, xs => Ss.Call.apply{t, g, xs, fs}, m2)) == Some{d} : Maybe<&2, Ss.Call>}, +good: Ss.T(Ss.Call.is_good(d))) -> Gc.Le(Rd.Call.words(d), 2n+Nat.add(Nat.add(Fs.Maybe.words(m1, False{}), Fs.Maybe.words(m2, False{})), Fs.Frames.words(fs))):
  match m1 m2:
    case Some{+f} Some{+p}:
      %K.some.inj(Ss.Call, Ss.Call.apply{t, f, p, fs}, d, e) : Gc.Le(Rd.Call.words(_), 2n+Nat.add(Nat.add(Fs.Val.words(f, False{}), Fs.Val.words(p, False{})), Fs.Frames.words(fs)))
      apply(t, f, p, fs, good.as(Ss.Call.apply{t, f, p, fs}, d, K.some.inj(Ss.Call, Ss.Call.apply{t, f, p, fs}, d, e), good))
    case Some{+f} None{}:
      K.none.some(Ss.Call, Gc.Le(Rd.Call.words(d), 2n+Nat.add(Nat.add(Fs.Val.words(f, False{}), 0n), Fs.Frames.words(fs))), d, e)
    case None{} +m0:
      K.none.some(Ss.Call, Gc.Le(Rd.Call.words(d), 2n+Nat.add(Nat.add(0n, Fs.Maybe.words(m0, False{})), Fs.Frames.words(fs))), d, e)

def app.fun(f: Fl.Val, +x: Fl.Val, +d0: Bool, +fs: List<&2, Fl.Frame>, +d: Ss.Call, +e: {Ss.App.call(d0, f, x, fs) == Some{d} : Maybe<&2, Ss.Call>}, +good: Ss.T(Ss.Call.is_good(d))) -> Gc.Le(Rd.Call.words(d), 2n+Nat.add(Nat.add(Fs.Val.words(f, False{}), Fs.Val.words(x, False{})), Fs.Frames.words(fs))):
  match f:
    case Fl.Val.lab{+k1}:
      K.none.some(Ss.Call, Gc.Le(Rd.Call.words(d), 2n+Nat.add(Nat.add(Fs.Val.words(Fl.Val.lab{k1}, False{}), Fs.Val.words(x, False{})), Fs.Frames.words(fs))), d, e)
    case Fl.Val.rfl{}:
      K.none.some(Ss.Call, Gc.Le(Rd.Call.words(d), 2n+Nat.add(Nat.add(Fs.Val.words(Fl.Val.rfl{}, False{}), Fs.Val.words(x, False{})), Fs.Frames.words(fs))), d, e)
    case Fl.Val.opq{}:
      K.none.some(Ss.Call, Gc.Le(Rd.Call.words(d), 2n+Nat.add(Nat.add(Fs.Val.words(Fl.Val.opq{}, False{}), Fs.Val.words(x, False{})), Fs.Frames.words(fs))), d, e)
    case Fl.Val.tup{+q1, +a1, +b1}:
      K.none.some(Ss.Call, Gc.Le(Rd.Call.words(d), 2n+Nat.add(Nat.add(Fs.Val.words(Fl.Val.tup{q1, a1, b1}, False{}), Fs.Val.words(x, False{})), Fs.Frames.words(fs))), d, e)
    case Fl.Val.ctor{+k1, +vs1}:
      K.none.some(Ss.Call, Gc.Le(Rd.Call.words(d), 2n+Nat.add(Nat.add(Fs.Val.words(Fl.Val.ctor{k1, vs1}, False{}), Fs.Val.words(x, False{})), Fs.Frames.words(fs))), d, e)
    case Fl.Val.nat{+n1}:
      K.none.some(Ss.Call, Gc.Le(Rd.Call.words(d), 2n+Nat.add(Nat.add(Fs.Val.words(Fl.Val.nat{n1}, False{}), Fs.Val.words(x, False{})), Fs.Frames.words(fs))), d, e)
    case Fl.Val.u32{+u1}:
      K.none.some(Ss.Call, Gc.Le(Rd.Call.words(d), 2n+Nat.add(Nat.add(Fs.Val.words(Fl.Val.u32{u1}, False{}), Fs.Val.words(x, False{})), Fs.Frames.words(fs))), d, e)
    case Fl.Val.word{+n1, +w1}:
      K.none.some(Ss.Call, Gc.Le(Rd.Call.words(d), 2n+Nat.add(Nat.add(Fs.Val.words(Fl.Val.word{n1, w1}, False{}), Fs.Val.words(x, False{})), Fs.Frames.words(fs))), d, e)
    case Fl.Val.odd{+k1}:
      K.none.some(Ss.Call, Gc.Le(Rd.Call.words(d), 2n+Nat.add(Nat.add(Fs.Val.words(Fl.Val.odd{k1}, False{}), Fs.Val.words(x, False{})), Fs.Frames.words(fs))), d, e)
    case Fl.Val.fun{+f1, +vs1}:
      %K.some.inj(Ss.Call, Ss.Call.block{f1, Fl.Way.fun{d0}, Fl.Val.con{x, vs1}, fs}, d, e) : Gc.Le(Rd.Call.words(_), 2n+Nat.add(Nat.add(Fs.Val.words(Fl.Val.fun{f1, vs1}, False{}), Fs.Val.words(x, False{})), Fs.Frames.words(fs)))
      fun(d0, f1, vs1, x, fs, good.as(Ss.Call.block{f1, Fl.Way.fun{d0}, Fl.Val.con{x, vs1}, fs}, d, K.some.inj(Ss.Call, Ss.Call.block{f1, Fl.Way.fun{d0}, Fl.Val.con{x, vs1}, fs}, d, e), good))
    case Fl.Val.exp{+f1, +vs1}:
      K.none.some(Ss.Call, Gc.Le(Rd.Call.words(d), 2n+Nat.add(Nat.add(Fs.Val.words(Fl.Val.exp{f1, vs1}, False{}), Fs.Val.words(x, False{})), Fs.Frames.words(fs))), d, e)
    case Fl.Val.nil{}:
      K.none.some(Ss.Call, Gc.Le(Rd.Call.words(d), 2n+Nat.add(Nat.add(Fs.Val.words(Fl.Val.nil{}, False{}), Fs.Val.words(x, False{})), Fs.Frames.words(fs))), d, e)
    case Fl.Val.con{+a1, +b1}:
      K.none.some(Ss.Call, Gc.Le(Rd.Call.words(d), 2n+Nat.add(Nat.add(Fs.Val.words(Fl.Val.con{a1, b1}, False{}), Fs.Val.words(x, False{})), Fs.Frames.words(fs))), d, e)

def app.of(m1: Maybe<&2, Fl.Val>, m2: Maybe<&2, Fl.Val>, +d0: Bool, +fs: List<&2, Fl.Frame>, +d: Ss.Call, +e: {Maybe.bind(&2, Fl.Val, Ss.Call, m1, g => Maybe.bind(&2, Fl.Val, Ss.Call, m2, z => Ss.App.call(d0, g, z, fs))) == Some{d} : Maybe<&2, Ss.Call>}, +good: Ss.T(Ss.Call.is_good(d))) -> Gc.Le(Rd.Call.words(d), 2n+Nat.add(Nat.add(Fs.Maybe.words(m1, False{}), Fs.Maybe.words(m2, False{})), Fs.Frames.words(fs))):
  match m1 m2:
    case Some{+f} Some{+x}:
      app.fun(f, x, d0, fs, d, e, good)
    case Some{+f} None{}:
      K.none.some(Ss.Call, Gc.Le(Rd.Call.words(d), 2n+Nat.add(Nat.add(Fs.Val.words(f, False{}), 0n), Fs.Frames.words(fs))), d, e)
    case None{} +m0:
      K.none.some(Ss.Call, Gc.Le(Rd.Call.words(d), 2n+Nat.add(Nat.add(0n, Fs.Maybe.words(m0, False{})), Fs.Frames.words(fs))), d, e)

def min.less(+a: Nat, +b: Nat, +w: Nat, +f: Nat, h: Gc.Le(w, 2n+Nat.add(0n, f))) -> Gc.Le(w, 2n+Nat.add(Nat.add(a, b), f)):
  L.lin([a, b, w, f], L.V{2n}, L.P{L.C{2n}, L.P{L.P{L.V{0n}, L.V{1n}}, L.V{3n}}}, [L.F{L.V{2n}, L.P{L.C{2n}, L.P{L.C{0n}, L.V{3n}}}}], (h, Unit{}), {==})

def min.lab(+u: Fl.Val, +v: Fl.Val, +fs: List<&2, Fl.Frame>, +d: Ss.Call, +j: List<&2, Word(8n)>, +e: {Some{Ss.Give.call(Fl.Val.lab{j}, fs)} == Some{d} : Maybe<&2, Ss.Call>}, +good: Ss.T(Ss.Call.is_good(d))) -> Gc.Le(Rd.Call.words(d), 2n+Nat.add(Nat.add(Fs.Val.words(u, False{}), Fs.Val.words(v, False{})), Fs.Frames.words(fs))):
  %K.some.inj(Ss.Call, Ss.Give.call(Fl.Val.lab{j}, fs), d, e) : Gc.Le(Rd.Call.words(_), 2n+Nat.add(Nat.add(Fs.Val.words(u, False{}), Fs.Val.words(v, False{})), Fs.Frames.words(fs)))
  min.less(Fs.Val.words(u, False{}), Fs.Val.words(v, False{}), Rd.Call.words(Ss.Give.call(Fl.Val.lab{j}, fs)), Fs.Frames.words(fs), give(Fl.Val.lab{j}, fs, good.as(Ss.Give.call(Fl.Val.lab{j}, fs), d, K.some.inj(Ss.Call, Ss.Give.call(Fl.Val.lab{j}, fs), d, e), good)))

def min.at(+u: Fl.Val, +v: Fl.Val, +fs: List<&2, Fl.Frame>, +d: Ss.Call, +e: {Ss.Min.call(Fl.Step.min(u, v, Nil{}, Nil{}), fs) == Some{d} : Maybe<&2, Ss.Call>}, +good: Ss.T(Ss.Call.is_good(d)), i: Mt.Meet(Fl.Step.min(u, v, Nil{}, Nil{}), Fl.Step.min(u, v, Nil{}, Nil{}), Nil{}, Nil{})) -> Gc.Le(Rd.Call.words(d), 2n+Nat.add(Nat.add(Fs.Val.words(u, False{}), Fs.Val.words(v, False{})), Fs.Frames.words(fs))):
  match i:
    case Inl{Tuple{+j, Tuple{q, _}}}:
      min.lab(u, v, fs, d, j, (%q : {Ss.Min.call(_, fs) == Some{d} : Maybe<&2, Ss.Call>}; e), good)
    case Inr{Tuple{q, _}}:
      K.none.some(Ss.Call, Gc.Le(Rd.Call.words(d), 2n+Nat.add(Nat.add(Fs.Val.words(u, False{}), Fs.Val.words(v, False{})), Fs.Frames.words(fs))), d, (%q : {Ss.Min.call(_, fs) == Some{d} : Maybe<&2, Ss.Call>}; e))

def min.of(m1: Maybe<&2, Fl.Val>, m2: Maybe<&2, Fl.Val>, +fs: List<&2, Fl.Frame>, +d: Ss.Call, +e: {Maybe.bind(&2, Fl.Val, Ss.Call, m1, x => Maybe.bind(&2, Fl.Val, Ss.Call, m2, z => Ss.Min.call(Fl.Step.min(x, z, Nil{}, Nil{}), fs))) == Some{d} : Maybe<&2, Ss.Call>}, +good: Ss.T(Ss.Call.is_good(d))) -> Gc.Le(Rd.Call.words(d), 2n+Nat.add(Nat.add(Fs.Maybe.words(m1, False{}), Fs.Maybe.words(m2, False{})), Fs.Frames.words(fs))):
  match m1 m2:
    case Some{+u} Some{+v}:
      min.at(u, v, fs, d, e, good, Mt.meet(u, v, Nil{}, Nil{}))
    case Some{+u} None{}:
      K.none.some(Ss.Call, Gc.Le(Rd.Call.words(d), 2n+Nat.add(Nat.add(Fs.Val.words(u, False{}), 0n), Fs.Frames.words(fs))), d, e)
    case None{} +m0:
      K.none.some(Ss.Call, Gc.Le(Rd.Call.words(d), 2n+Nat.add(Nat.add(0n, Fs.Maybe.words(m0, False{})), Fs.Frames.words(fs))), d, e)

# LAW: the call at the end of a block holds the words that Flow counts there, and the bottom frame
def tail(s: Fl.State, +d: Ss.Call, +e: {Ss.Tail.call(s) == Some{d} : Maybe<&2, Ss.Call>}, +good: Ss.T(Ss.Call.is_good(d))) -> Gc.Le(Rd.Call.words(d), 2n+Fs.State.words(s)):
  match s:
    case Fl.State{Fl.Code.ret{+a}, +e0, +fs}:
      ret.of(Fl.Atom.val(e0, a), fs, d, e, good)
    case Fl.State{Fl.Code.eval{+a}, +e0, +fs}:
      eval.of(Fl.Atom.val(e0, a), fs, d, e, good)
    case Fl.State{Fl.Code.app{+d0, +a, +b}, +e0, +fs}:
      app.of(Fl.Atom.val(e0, a), Fl.Atom.val(e0, b), d0, fs, d, e, good)
    case Fl.State{Fl.Code.apply{+t, +a, +b}, +e0, +fs}:
      apply.of(Fl.Atom.val(e0, a), Fl.Atom.val(e0, b), t, fs, d, e, good)
    case Fl.State{Fl.Code.jump{+f, +as}, +e0, +fs}:
      jump.of(Fl.Atom.vals(e0, as), f, fs, d, e, good)
    case Fl.State{Fl.Code.min{+a, +b}, +e0, +fs}:
      min.of(Fl.Atom.val(e0, a), Fl.Atom.val(e0, b), fs, d, e, good)
    case Fl.State{Fl.Code.push{+x0, +x1, +x2}, +e0, +fs}:
      K.none.some(Ss.Call, Gc.Le(Rd.Call.words(d), 2n+Fs.State.words(Fl.State{Fl.Code.push{x0, x1, x2}, e0, fs})), d, e)
    case Fl.State{Fl.Code.open{+x0, +x1}, +e0, +fs}:
      K.none.some(Ss.Call, Gc.Le(Rd.Call.words(d), 2n+Fs.State.words(Fl.State{Fl.Code.open{x0, x1}, e0, fs})), d, e)
    case Fl.State{Fl.Code.split{+x0, +x1, +x2}, +e0, +fs}:
      K.none.some(Ss.Call, Gc.Le(Rd.Call.words(d), 2n+Fs.State.words(Fl.State{Fl.Code.split{x0, x1, x2}, e0, fs})), d, e)
    case Fl.State{Fl.Code.unpair{+x0, +x1}, +e0, +fs}:
      K.none.some(Ss.Call, Gc.Le(Rd.Call.words(d), 2n+Fs.State.words(Fl.State{Fl.Code.unpair{x0, x1}, e0, fs})), d, e)
    case Fl.State{Fl.Code.pair{+x0, +x1, +x2}, +e0, +fs}:
      K.none.some(Ss.Call, Gc.Le(Rd.Call.words(d), 2n+Fs.State.words(Fl.State{Fl.Code.pair{x0, x1, x2}, e0, fs})), d, e)
    case Fl.State{Fl.Code.data{+x0, +x1}, +e0, +fs}:
      K.none.some(Ss.Call, Gc.Le(Rd.Call.words(d), 2n+Fs.State.words(Fl.State{Fl.Code.data{x0, x1}, e0, fs})), d, e)
    case Fl.State{Fl.Code.rfl{+x0, +x1}, +e0, +fs}:
      K.none.some(Ss.Call, Gc.Le(Rd.Call.words(d), 2n+Fs.State.words(Fl.State{Fl.Code.rfl{x0, x1}, e0, fs})), d, e)
    case Fl.State{Fl.Code.mat{+x0, +x1, +x2, +x3}, +e0, +fs}:
      K.none.some(Ss.Call, Gc.Le(Rd.Call.words(d), 2n+Fs.State.words(Fl.State{Fl.Code.mat{x0, x1, x2, x3}, e0, fs})), d, e)
    case Fl.State{Fl.Code.norm{+x0, +x1}, +e0, +fs}:
      K.none.some(Ss.Call, Gc.Le(Rd.Call.words(d), 2n+Fs.State.words(Fl.State{Fl.Code.norm{x0, x1}, e0, fs})), d, e)
    case Fl.State{Fl.Code.arm{+x0, +x1, +x2, +x3, +x4, +x5}, +e0, +fs}:
      K.none.some(Ss.Call, Gc.Le(Rd.Call.words(d), 2n+Fs.State.words(Fl.State{Fl.Code.arm{x0, x1, x2, x3, x4, x5}, e0, fs})), d, e)
    case Fl.State{Fl.Code.more{+x0, +x1, +x2}, +e0, +fs}:
      K.none.some(Ss.Call, Gc.Le(Rd.Call.words(d), 2n+Fs.State.words(Fl.State{Fl.Code.more{x0, x1, x2}, e0, fs})), d, e)
    case Fl.State{Fl.Code.num{+x0, +x1, +x2, +x3}, +e0, +fs}:
      K.none.some(Ss.Call, Gc.Le(Rd.Call.words(d), 2n+Fs.State.words(Fl.State{Fl.Code.num{x0, x1, x2, x3}, e0, fs})), d, e)
    case Fl.State{Fl.Code.test{+x0, +x1, +x2, +x3, +x4}, +e0, +fs}:
      K.none.some(Ss.Call, Gc.Le(Rd.Call.words(d), 2n+Fs.State.words(Fl.State{Fl.Code.test{x0, x1, x2, x3, x4}, e0, fs})), d, e)
    case Fl.State{Fl.Code.len{+x0, +x1, +x2}, +e0, +fs}:
      K.none.some(Ss.Call, Gc.Le(Rd.Call.words(d), 2n+Fs.State.words(Fl.State{Fl.Code.len{x0, x1, x2}, e0, fs})), d, e)
    case Fl.State{Fl.Code.at{+x0, +x1, +x2, +x3, +x4}, +e0, +fs}:
      K.none.some(Ss.Call, Gc.Le(Rd.Call.words(d), 2n+Fs.State.words(Fl.State{Fl.Code.at{x0, x1, x2, x3, x4}, e0, fs})), d, e)
    case Fl.State{Fl.Code.put{+x0, +x1, +x2, +x3, +x4, +x5}, +e0, +fs}:
      K.none.some(Ss.Call, Gc.Le(Rd.Call.words(d), 2n+Fs.State.words(Fl.State{Fl.Code.put{x0, x1, x2, x3, x4, x5}, e0, fs})), d, e)
    case Fl.State{Fl.Code.stuck{}, +e0, +fs}:
      K.none.some(Ss.Call, Gc.Le(Rd.Call.words(d), 2n+Fs.State.words(Fl.State{Fl.Code.stuck{}, e0, fs})), d, e)
    case Fl.State{Fl.Code.op{Fl.Op.tup{+x0, +x1, +x2}, +c1}, +e0, +fs}:
      K.none.some(Ss.Call, Gc.Le(Rd.Call.words(d), 2n+Fs.State.words(Fl.State{Fl.Code.op{Fl.Op.tup{x0, x1, x2}, c1}, e0, fs})), d, e)
    case Fl.State{Fl.Code.op{Fl.Op.con{+x0, +x1}, +c1}, +e0, +fs}:
      K.none.some(Ss.Call, Gc.Le(Rd.Call.words(d), 2n+Fs.State.words(Fl.State{Fl.Code.op{Fl.Op.con{x0, x1}, c1}, e0, fs})), d, e)
    case Fl.State{Fl.Code.op{Fl.Op.ctor{+x0, +x1}, +c1}, +e0, +fs}:
      K.none.some(Ss.Call, Gc.Le(Rd.Call.words(d), 2n+Fs.State.words(Fl.State{Fl.Code.op{Fl.Op.ctor{x0, x1}, c1}, e0, fs})), d, e)
    case Fl.State{Fl.Code.op{Fl.Op.fun{+x0, +x1}, +c1}, +e0, +fs}:
      K.none.some(Ss.Call, Gc.Le(Rd.Call.words(d), 2n+Fs.State.words(Fl.State{Fl.Code.op{Fl.Op.fun{x0, x1}, c1}, e0, fs})), d, e)
    case Fl.State{Fl.Code.op{Fl.Op.exp{+x0, +x1}, +c1}, +e0, +fs}:
      K.none.some(Ss.Call, Gc.Le(Rd.Call.words(d), 2n+Fs.State.words(Fl.State{Fl.Code.op{Fl.Op.exp{x0, x1}, c1}, e0, fs})), d, e)
    case Fl.State{Fl.Code.op{Fl.Op.prim{+x0, +x1, +x2}, +c1}, +e0, +fs}:
      K.none.some(Ss.Call, Gc.Le(Rd.Call.words(d), 2n+Fs.State.words(Fl.State{Fl.Code.op{Fl.Op.prim{x0, x1, x2}, c1}, e0, fs})), d, e)
    case Fl.State{Fl.Code.op{Fl.Op.pick{+x0, +x1, +x2, +x3, +x4}, +c1}, +e0, +fs}:
      K.none.some(Ss.Call, Gc.Le(Rd.Call.words(d), 2n+Fs.State.words(Fl.State{Fl.Code.op{Fl.Op.pick{x0, x1, x2, x3, x4}, c1}, e0, fs})), d, e)
    case Fl.State{Fl.Code.op{Fl.Op.whole{+x0}, +c1}, +e0, +fs}:
      K.none.some(Ss.Call, Gc.Le(Rd.Call.words(d), 2n+Fs.State.words(Fl.State{Fl.Code.op{Fl.Op.whole{x0}, c1}, e0, fs})), d, e)
