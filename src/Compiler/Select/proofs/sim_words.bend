# selection: the words of a call are those that Flow counts
# =========================================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../../Shared/proofs/lin.bend as L
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_round.bend as Rd
import ./sim_meet.bend as Mt
import ../../../Shared/proofs/split.bend as By
import ./good_list.bend as Gl
import ../../../Shared/proofs/arith.bend as A
import ./terms.bend as Te

# Values
# ------

# the words of two trees
def add.words(vs: Fl.Val, z: Gc.Tree) -> Nat:
  Nat.add(Fs.Val.words(vs, True{}), Gc.Tree.words(z))

def words.append(vs: Fl.Val, z: Gc.Tree) -> Nat:
  Gc.Tree.words(Re.Trees.append(Re.Val.tree(vs, True{}), z))

def le.words(d: Ss.Call, f: Fl.Val, x: Fl.Val, fs: List<&2, Fl.Frame>) -> Data:
  Gc.Le(Rd.Call.words(d), 2n+Nat.add(Nat.add(Fs.Val.words(f, False{}), Fs.Val.words(x, False{})), Fs.Frames.words(fs)))

def some.Le(-d: Ss.Call, -s: Fl.State, e: {None{} == Some{d} : Maybe<&2, (Ss.Call)>}) ->  Gc.Le(Rd.Call.words(d), 2n+Fs.State.words(s)):
  K.none.some(Ss.Call, Gc.Le(Rd.Call.words(d), 2n+Fs.State.words(s)), d, e)

def pair.eq(+x: Gc.Tree, +y: Gc.Tree, +a: Nat, +b: Nat, e: {Gc.Tree.words(x) == a : Nat}, g: {Gc.Tree.words(y) == b : Nat}) -> {Gc.Tree.words(Re.Pair.trees(x, y)) == Nat.add(a, b) : Nat}:
  A.add.both(Gc.Tree.words(x), Nat.add(Gc.Tree.words(y), 0n), a, b, e, (%g : {Nat.add(Gc.Tree.words(y), 0n) == _ : Nat}; K.add.zero(Gc.Tree.words(y))))

def List.is(p: Re.Place) -> Bool:
  match p:
    case Re.Place.value{}:
      False{}
    case _:
      True{}

# the list of the values vs has as many trees
def count(vs: Fl.Val, p: Re.Place, +h: K.Yes(Re.Val.is_good(vs, p)), l: K.Yes(List.is(p))) -> {Re.count.tree(vs) == Fl.Val.length(vs) : Nat}:
  match vs p:
    case Fl.Val.con{+a, +b} Re.Place.held{}:
      %count(b, p, K.and.r(Re.is_good.value(a), Re.Val.is_good(b, p), h), {==}) : {1n+Re.count.tree(b) == 1n+_ : Nat}
      {==}
    case Fl.Val.con{+a, +b} Re.Place.fields{}:
      %count(b, p, K.and.r(Fl.Val.is_term(a) && Re.is_good.value(a), Re.Val.is_good(b, p), h), {==}) : {1n+Re.count.tree(b) == 1n+_ : Nat}
      {==}
    case Fl.Val.con{_, +b} Re.Place.value{}:
      K.ff({1n+Re.count.tree(b) == 1n+Fl.Val.length(b) : Nat}, l)
    case Fl.Val.nil{} _:
      {==}
    case Fl.Val.lab{_} Re.Place.held{}:
      K.ff({Re.count.tree(vs) == Fl.Val.length(vs) : Nat}, h)
    case Fl.Val.lab{_} Re.Place.fields{}:
      K.ff({Re.count.tree(vs) == Fl.Val.length(vs) : Nat}, h)
    case Fl.Val.lab{_} Re.Place.value{}:
      K.ff({Re.count.tree(vs) == Fl.Val.length(vs) : Nat}, l)
    case Fl.Val.rfl{} Re.Place.held{}:
      K.ff({Re.count.tree(vs) == Fl.Val.length(vs) : Nat}, h)
    case Fl.Val.rfl{} Re.Place.fields{}:
      K.ff({Re.count.tree(vs) == Fl.Val.length(vs) : Nat}, h)
    case Fl.Val.rfl{} Re.Place.value{}:
      K.ff({Re.count.tree(vs) == Fl.Val.length(vs) : Nat}, l)
    case Fl.Val.opq{} Re.Place.held{}:
      K.ff({Re.count.tree(vs) == Fl.Val.length(vs) : Nat}, h)
    case Fl.Val.opq{} Re.Place.fields{}:
      K.ff({Re.count.tree(vs) == Fl.Val.length(vs) : Nat}, h)
    case Fl.Val.opq{} Re.Place.value{}:
      K.ff({Re.count.tree(vs) == Fl.Val.length(vs) : Nat}, l)
    case Fl.Val.tup{_, _, _} Re.Place.held{}:
      K.ff({Re.count.tree(vs) == Fl.Val.length(vs) : Nat}, h)
    case Fl.Val.tup{_, _, _} Re.Place.fields{}:
      K.ff({Re.count.tree(vs) == Fl.Val.length(vs) : Nat}, h)
    case Fl.Val.tup{_, _, _} Re.Place.value{}:
      K.ff({Re.count.tree(vs) == Fl.Val.length(vs) : Nat}, l)
    case Fl.Val.ctor{_, _} Re.Place.held{}:
      K.ff({Re.count.tree(vs) == Fl.Val.length(vs) : Nat}, h)
    case Fl.Val.ctor{_, _} Re.Place.fields{}:
      K.ff({Re.count.tree(vs) == Fl.Val.length(vs) : Nat}, h)
    case Fl.Val.ctor{_, _} Re.Place.value{}:
      K.ff({Re.count.tree(vs) == Fl.Val.length(vs) : Nat}, l)
    case Fl.Val.nat{_} Re.Place.held{}:
      K.ff({Re.count.tree(vs) == Fl.Val.length(vs) : Nat}, h)
    case Fl.Val.nat{_} Re.Place.fields{}:
      K.ff({Re.count.tree(vs) == Fl.Val.length(vs) : Nat}, h)
    case Fl.Val.nat{_} Re.Place.value{}:
      K.ff({Re.count.tree(vs) == Fl.Val.length(vs) : Nat}, l)
    case Fl.Val.u32{_} Re.Place.held{}:
      K.ff({Re.count.tree(vs) == Fl.Val.length(vs) : Nat}, h)
    case Fl.Val.u32{_} Re.Place.fields{}:
      K.ff({Re.count.tree(vs) == Fl.Val.length(vs) : Nat}, h)
    case Fl.Val.u32{_} Re.Place.value{}:
      K.ff({Re.count.tree(vs) == Fl.Val.length(vs) : Nat}, l)
    case Fl.Val.word{_, _} Re.Place.held{}:
      K.ff({Re.count.tree(vs) == Fl.Val.length(vs) : Nat}, h)
    case Fl.Val.word{_, _} Re.Place.fields{}:
      K.ff({Re.count.tree(vs) == Fl.Val.length(vs) : Nat}, h)
    case Fl.Val.word{_, _} Re.Place.value{}:
      K.ff({Re.count.tree(vs) == Fl.Val.length(vs) : Nat}, l)
    case Fl.Val.odd{_} Re.Place.held{}:
      K.ff({Re.count.tree(vs) == Fl.Val.length(vs) : Nat}, h)
    case Fl.Val.odd{_} Re.Place.fields{}:
      K.ff({Re.count.tree(vs) == Fl.Val.length(vs) : Nat}, h)
    case Fl.Val.odd{_} Re.Place.value{}:
      K.ff({Re.count.tree(vs) == Fl.Val.length(vs) : Nat}, l)
    case Fl.Val.fun{_, _} Re.Place.held{}:
      K.ff({Re.count.tree(vs) == Fl.Val.length(vs) : Nat}, h)
    case Fl.Val.fun{_, _} Re.Place.fields{}:
      K.ff({Re.count.tree(vs) == Fl.Val.length(vs) : Nat}, h)
    case Fl.Val.fun{_, _} Re.Place.value{}:
      K.ff({Re.count.tree(vs) == Fl.Val.length(vs) : Nat}, l)
    case Fl.Val.exp{_, _} Re.Place.held{}:
      K.ff({Re.count.tree(vs) == Fl.Val.length(vs) : Nat}, h)
    case Fl.Val.exp{_, _} Re.Place.fields{}:
      K.ff({Re.count.tree(vs) == Fl.Val.length(vs) : Nat}, h)
    case Fl.Val.exp{_, _} Re.Place.value{}:
      K.ff({Re.count.tree(vs) == Fl.Val.length(vs) : Nat}, l)

def fun.words(n: Nat, +f1: Nt.Fn, +xs: Gc.Tree, +r: Nat, c: {Gc.Tree.count(xs) == n : Nat}, e: {Gc.Tree.words(xs) == r : Nat}) -> {Gc.Tree.words(Re.Held.tree(n, Nt.Wd.fun{f1}, Nt.Cell.fun{}, f1, xs)) == Fs.Held.words(n, r) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      %A.add.both(Gc.Tree.count(xs), Gc.Tree.words(xs), 1n+p, r, c, e) : {1n+Nat.add(Gc.Tree.count(xs), Gc.Tree.words(xs)) == 1n+_ : Nat}
      {==}

def exp.words(n: Nat, +f1: Nt.Fn, +xs: Gc.Tree, +r: Nat, c: {Gc.Tree.count(xs) == n : Nat}, e: {Gc.Tree.words(xs) == r : Nat}) -> {Gc.Tree.words(Re.Held.tree(n, Nt.Wd.exp{f1}, Nt.Cell.exp{}, f1, xs)) == Fs.Held.words(n, r) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      %A.add.both(Gc.Tree.count(xs), Gc.Tree.words(xs), 1n+p, r, c, e) : {1n+Nat.add(Gc.Tree.count(xs), Gc.Tree.words(xs)) == 1n+_ : Nat}
      {==}

# fields with no field have no words
def none(+vs: Fl.Val, +h: K.Yes(Re.is_good.fields(vs))) -> K.Yes(Bool.or(Nat.is_lt(0n, Fl.Val.length(vs)), Nat.is_eq(Fs.Val.words(vs, True{}), 0n))):
  Gl.cases(vs => K.Yes(Bool.or(Nat.is_lt(0n, Fl.Val.length(vs)), Nat.is_eq(Fs.Val.words(vs, True{}), 0n))), {==}, a0 => b0 => _ => {==}, vs, h)

def list.words(b: Fl.Val, +x: Gc.Tree, +y: Gc.Tree, +n: Nat, +r: Nat, e: {Gc.Tree.words(x) == n : Nat}, g: {Gc.Tree.words(y) == r : Nat}) -> {Gc.Tree.words(Re.List.tree(b, x, y)) == Fs.List.words(b, n, r) : Nat}:
  match b:
    case Fl.Val.nil{}:
      e
    case Fl.Val.lab{_}:
      %pair.eq(x, y, n, r, e, g) : {2n+Gc.Tree.words(Re.Pair.trees(x, y)) == 2n+_ : Nat}
      {==}
    case Fl.Val.rfl{}:
      %pair.eq(x, y, n, r, e, g) : {2n+Gc.Tree.words(Re.Pair.trees(x, y)) == 2n+_ : Nat}
      {==}
    case Fl.Val.opq{}:
      %pair.eq(x, y, n, r, e, g) : {2n+Gc.Tree.words(Re.Pair.trees(x, y)) == 2n+_ : Nat}
      {==}
    case Fl.Val.tup{_, _, _}:
      %pair.eq(x, y, n, r, e, g) : {2n+Gc.Tree.words(Re.Pair.trees(x, y)) == 2n+_ : Nat}
      {==}
    case Fl.Val.ctor{_, _}:
      %pair.eq(x, y, n, r, e, g) : {2n+Gc.Tree.words(Re.Pair.trees(x, y)) == 2n+_ : Nat}
      {==}
    case Fl.Val.nat{_}:
      %pair.eq(x, y, n, r, e, g) : {2n+Gc.Tree.words(Re.Pair.trees(x, y)) == 2n+_ : Nat}
      {==}
    case Fl.Val.u32{_}:
      %pair.eq(x, y, n, r, e, g) : {2n+Gc.Tree.words(Re.Pair.trees(x, y)) == 2n+_ : Nat}
      {==}
    case Fl.Val.word{_, _}:
      %pair.eq(x, y, n, r, e, g) : {2n+Gc.Tree.words(Re.Pair.trees(x, y)) == 2n+_ : Nat}
      {==}
    case Fl.Val.odd{_}:
      %pair.eq(x, y, n, r, e, g) : {2n+Gc.Tree.words(Re.Pair.trees(x, y)) == 2n+_ : Nat}
      {==}
    case Fl.Val.fun{_, _}:
      %pair.eq(x, y, n, r, e, g) : {2n+Gc.Tree.words(Re.Pair.trees(x, y)) == 2n+_ : Nat}
      {==}
    case Fl.Val.exp{_, _}:
      %pair.eq(x, y, n, r, e, g) : {2n+Gc.Tree.words(Re.Pair.trees(x, y)) == 2n+_ : Nat}
      {==}
    case Fl.Val.con{_, _}:
      %pair.eq(x, y, n, r, e, g) : {2n+Gc.Tree.words(Re.Pair.trees(x, y)) == 2n+_ : Nat}
      {==}

# LAW: the tree of a good value has the words that Flow counts
def words(v: Fl.Val, p: Re.Place, +h: K.Yes(Re.Val.is_good(v, p))) -> {Gc.Tree.words(Re.Val.tree(v, List.is(p))) == Fs.Val.words(v, List.is(p)) : Nat}:
  match v p:
    case Fl.Val.lab{_} Re.Place.value{}:
      {==}
    case Fl.Val.lab{_} Re.Place.held{}:
      K.ff({Re.words.tree(v) == Fs.Val.words(v, True{}) : Nat}, h)
    case Fl.Val.lab{_} Re.Place.fields{}:
      K.ff({Re.words.tree(v) == Fs.Val.words(v, True{}) : Nat}, h)
    case Fl.Val.rfl{} Re.Place.value{}:
      {==}
    case Fl.Val.rfl{} Re.Place.held{}:
      K.ff({Re.words.tree(v) == Fs.Val.words(v, True{}) : Nat}, h)
    case Fl.Val.rfl{} Re.Place.fields{}:
      K.ff({Re.words.tree(v) == Fs.Val.words(v, True{}) : Nat}, h)
    case Fl.Val.opq{} Re.Place.value{}:
      {==}
    case Fl.Val.opq{} Re.Place.held{}:
      K.ff({Re.words.tree(v) == Fs.Val.words(v, True{}) : Nat}, h)
    case Fl.Val.opq{} Re.Place.fields{}:
      K.ff({Re.words.tree(v) == Fs.Val.words(v, True{}) : Nat}, h)
    case Fl.Val.tup{_, +a1, +b1} Re.Place.value{}:
      %pair.eq(Re.Val.tree(a1, False{}), Re.Val.tree(b1, False{}), Fs.Val.words(a1, False{}), Fs.Val.words(b1, False{}), words(a1, p, K.and.r(Fl.Val.is_term(a1) && Fl.Val.is_term(b1), Re.Val.is_good(a1, p), K.and.l(Fl.Val.is_term(a1) && Fl.Val.is_term(b1) && Re.Val.is_good(a1, p), Re.Val.is_good(b1, p), h))), words(b1, p, K.and.r(Fl.Val.is_term(a1) && Fl.Val.is_term(b1) && Re.Val.is_good(a1, p), Re.Val.is_good(b1, p), h))) : {2n+Gc.Tree.words(Re.Pair.trees(Re.Val.tree(a1, False{}), Re.Val.tree(b1, False{}))) == 2n+_ : Nat}
      {==}
    case Fl.Val.tup{_, _, _} Re.Place.held{}:
      K.ff({Re.words.tree(v) == Fs.Val.words(v, True{}) : Nat}, h)
    case Fl.Val.tup{_, _, _} Re.Place.fields{}:
      K.ff({Re.words.tree(v) == Fs.Val.words(v, True{}) : Nat}, h)
    case Fl.Val.ctor{+k1, +vs1} Re.Place.value{}:
      +t1 = K.and.r(Te.is_lt.of2(vs1), Re.is_good.fields(vs1), h)
      By.nat(Fl.Val.length(vs1), n => @c: {Re.count.tree(vs1) == n : Nat} -> @none2: K.Yes(Bool.or(Nat.is_lt(0n, n), Nat.is_eq(Fs.Val.words(vs1, True{}), 0n))) -> {Gc.Tree.words(Re.tree.is_data(n, k1, v, vs1)) == Nat.add(n, Fs.Val.words(vs1, True{})) : Nat}, c => none2 => Equal.sym(Nat, Fs.Val.words(vs1, True{}), 0n, K.eq.nat(Fs.Val.words(vs1, True{}), 0n, none2)), p2 => c => none2 => A.add.both(Re.count.tree(vs1), Re.words.tree(vs1), 1n+p2, Fs.Val.words(vs1, True{}), c, words(vs1, Re.Place.fields{}, t1)))(count(vs1, Re.Place.fields{}, t1, {==}))(none(vs1, t1))
    case Fl.Val.ctor{_, _} Re.Place.held{}:
      K.ff({Re.words.tree(v) == Fs.Val.words(v, True{}) : Nat}, h)
    case Fl.Val.ctor{_, _} Re.Place.fields{}:
      K.ff({Re.words.tree(v) == Fs.Val.words(v, True{}) : Nat}, h)
    case Fl.Val.nat{+n1} Re.Place.value{}:
      (%Equal.sym(Bool, Nt.Nat.fits(n1), True{}, h) : {0n == Fs.Nat.words(_, n1) : Nat}; {==})
    case Fl.Val.nat{_} Re.Place.held{}:
      K.ff({Re.words.tree(v) == Fs.Val.words(v, True{}) : Nat}, h)
    case Fl.Val.nat{_} Re.Place.fields{}:
      K.ff({Re.words.tree(v) == Fs.Val.words(v, True{}) : Nat}, h)
    case Fl.Val.u32{_} Re.Place.value{}:
      {==}
    case Fl.Val.u32{_} Re.Place.held{}:
      K.ff({Re.words.tree(v) == Fs.Val.words(v, True{}) : Nat}, h)
    case Fl.Val.u32{_} Re.Place.fields{}:
      K.ff({Re.words.tree(v) == Fs.Val.words(v, True{}) : Nat}, h)
    case Fl.Val.word{_, _} Re.Place.value{}:
      {==}
    case Fl.Val.word{_, _} Re.Place.held{}:
      K.ff({Re.words.tree(v) == Fs.Val.words(v, True{}) : Nat}, h)
    case Fl.Val.word{_, _} Re.Place.fields{}:
      K.ff({Re.words.tree(v) == Fs.Val.words(v, True{}) : Nat}, h)
    case Fl.Val.odd{_} Re.Place.value{}:
      {==}
    case Fl.Val.odd{_} Re.Place.held{}:
      K.ff({Re.words.tree(v) == Fs.Val.words(v, True{}) : Nat}, h)
    case Fl.Val.odd{_} Re.Place.fields{}:
      K.ff({Re.words.tree(v) == Fs.Val.words(v, True{}) : Nat}, h)
    case Fl.Val.fun{+f1, +vs1} Re.Place.value{}:
      fun.words(Fl.Val.length(vs1), f1, Re.Val.tree(vs1, True{}), Fs.Val.words(vs1, True{}), count(vs1, Re.Place.held{}, h, {==}), words(vs1, Re.Place.held{}, h))
    case Fl.Val.fun{_, _} Re.Place.held{}:
      K.ff({Re.words.tree(v) == Fs.Val.words(v, True{}) : Nat}, h)
    case Fl.Val.fun{_, _} Re.Place.fields{}:
      K.ff({Re.words.tree(v) == Fs.Val.words(v, True{}) : Nat}, h)
    case Fl.Val.exp{+f1, +vs1} Re.Place.value{}:
      exp.words(Fl.Val.length(vs1), f1, Re.Val.tree(vs1, True{}), Fs.Val.words(vs1, True{}), count(vs1, Re.Place.held{}, h, {==}), words(vs1, Re.Place.held{}, h))
    case Fl.Val.exp{_, _} Re.Place.held{}:
      K.ff({Re.words.tree(v) == Fs.Val.words(v, True{}) : Nat}, h)
    case Fl.Val.exp{_, _} Re.Place.fields{}:
      K.ff({Re.words.tree(v) == Fs.Val.words(v, True{}) : Nat}, h)
    case Fl.Val.nil{} Re.Place.value{}:
      {==}
    case Fl.Val.nil{} Re.Place.held{}:
      {==}
    case Fl.Val.nil{} Re.Place.fields{}:
      {==}
    case Fl.Val.con{+a1, +b1} Re.Place.value{}:
      list.words(b1, Re.Val.tree(a1, False{}), Re.Val.tree(b1, False{}), Fs.Val.words(a1, False{}), Fs.Val.words(b1, False{}), words(a1, p, K.and.r(Fl.Val.is_term(a1), Re.Val.is_good(a1, p), K.and.l(Fl.Val.is_term(a1) && Re.Val.is_good(a1, p), Re.Val.is_good(b1, p), h))), words(b1, p, K.and.r(Fl.Val.is_term(a1) && Re.Val.is_good(a1, p), Re.Val.is_good(b1, p), h)))
    case Fl.Val.con{+a1, +b1} Re.Place.held{}:
      A.add.both(Gc.Tree.words(Re.Val.tree(a1, False{})), Re.words.tree(b1), Fs.Val.words(a1, False{}), Fs.Val.words(b1, True{}), words(a1, Re.Place.value{}, K.and.l(Re.is_good.value(a1), Re.Val.is_good(b1, p), h)), words(b1, p, K.and.r(Re.is_good.value(a1), Re.Val.is_good(b1, p), h)))
    case Fl.Val.con{+a1, +b1} Re.Place.fields{}:
      A.add.both(Gc.Tree.words(Re.Val.tree(a1, False{})), Re.words.tree(b1), Fs.Val.words(a1, False{}), Fs.Val.words(b1, True{}), words(a1, Re.Place.value{}, K.and.r(Fl.Val.is_term(a1), Re.is_good.value(a1), K.and.l(Fl.Val.is_term(a1) && Re.is_good.value(a1), Re.Val.is_good(b1, p), h))), words(b1, p, K.and.r(Fl.Val.is_term(a1) && Re.is_good.value(a1), Re.Val.is_good(b1, p), h)))

# the same for one value, and for a list
def value(+v: Fl.Val, h: K.Yes(Re.is_good.value(v))) -> {Gc.Tree.words(Re.Tree.of(v)) == Fs.Val.words(v, False{}) : Nat}:
  words(v, Re.Place.value{}, h)

def held(+vs: Fl.Val, h: K.Yes(Re.is_good.held(vs))) -> {Re.words.tree(vs) == Fs.Val.words(vs, True{}) : Nat}:
  words(vs, Re.Place.held{}, h)
# Frames
# ------


# LAW: the frames of a run have the words that Flow counts, and the bottom frame has two more
def frames(fs: List<&2, Fl.Frame>, +h: K.Yes(Re.Frames.are_good(fs))) -> {Re.words.tree2(fs) == 2n+Fs.Frames.words(fs) : Nat}:
  match fs:
    case Nil{}:
      {==}
    case Con{Fl.Frame{+f, +vs}, +rest}:
      +hv = K.and.l(Re.is_good.held(vs), Re.Frames.are_good(rest), h)
      -t1 = Nat.add(Nat.add(Fl.Val.length(vs), Fs.Val.words(vs, True{})), Fs.Frames.words(rest))
      %Equal.sym(Nat, Gc.Tree.count(Re.Val.tree(vs, True{})), Fl.Val.length(vs), count(vs, Re.Place.held{}, hv, {==})) : {Nat.add(2n+_, Nat.add(Gc.Tree.words(Re.Frames.tree(rest)), Gc.Tree.words(Re.Val.tree(vs, True{})))) == 4n+t1 : Nat}
      %Equal.sym(Nat, Gc.Tree.words(Re.Val.tree(vs, True{})), Fs.Val.words(vs, True{}), held(vs, hv)) : {Nat.add(2n+Fl.Val.length(vs), Nat.add(Gc.Tree.words(Re.Frames.tree(rest)), _)) == 4n+t1 : Nat}
      %Equal.sym(Nat, Gc.Tree.words(Re.Frames.tree(rest)), 2n+Fs.Frames.words(rest), frames(rest, K.and.r(Re.is_good.held(vs), Re.Frames.are_good(rest), h))) : {Nat.add(2n+Fl.Val.length(vs), Nat.add(_, Fs.Val.words(vs, True{}))) == 4n+t1 : Nat}
      L.eq([Fl.Val.length(vs), Fs.Val.words(vs, True{}), Fs.Frames.words(rest)], [], L.P{L.P{L.C{2n}, L.V{0n}}, L.P{L.P{L.C{2n}, L.V{2n}}, L.V{1n}}}, L.P{L.C{4n}, L.p.P3()}, {==})

# Calls
# -----

# w words and the frames f
def two(+x: Gc.Tree, +y: Gc.Tree, +w: Nat, +f: Nat, e: {Gc.Tree.words(x) == w : Nat}, g: {Gc.Tree.words(y) == 2n+f : Nat}) -> Gc.Le(Gc.Tree.words(Re.Pair.trees(x, y)), 2n+Nat.add(w, f)):
  %Equal.sym(Nat, Gc.Tree.words(x), w, e) : Gc.Le(Nat.add(_, Nat.add(Gc.Tree.words(y), 0n)), 2n+Nat.add(w, f))
  %Equal.sym(Nat, Gc.Tree.words(y), 2n+f, g) : Gc.Le(Nat.add(w, Nat.add(_, 0n)), 2n+Nat.add(w, f))
  L.le([w, f], Nil{}, L.P{L.V{0n}, L.P{L.P{L.C{2n}, L.V{1n}}, L.C{0n}}}, L.p.C2(), {==})

def three(+x: Gc.Tree, +y: Gc.Tree, +z: Gc.Tree, +w: Nat, +v: Nat, +f: Nat, e: {Gc.Tree.words(x) == w : Nat}, e2: {Gc.Tree.words(y) == v : Nat}, g: Gc.Le(Gc.Tree.words(z), 2n+f)) -> Gc.Le(Gc.Tree.words(Gc.Tree.con{x, Gc.Tree.con{y, z}}), 2n+Nat.add(Nat.add(w, v), f)):
  %Equal.sym(Nat, Gc.Tree.words(x), w, e) : Gc.Le(Nat.add(_, Nat.add(Gc.Tree.words(y), Gc.Tree.words(z))), 2n+Nat.add(Nat.add(w, v), f))
  %Equal.sym(Nat, Gc.Tree.words(y), v, e2) : Gc.Le(Nat.add(w, Nat.add(_, Gc.Tree.words(z))), 2n+Nat.add(Nat.add(w, v), f))
  L.le([w, v, Gc.Tree.words(z), f], [L.F{L.V{2n}, L.P{L.C{2n}, L.V{3n}}}], L.p.V(), L.P{L.C{2n}, L.P{L.P{L.V{0n}, L.V{1n}}, L.V{3n}}}, (g, {==}))

def one(+y: Gc.Tree, +f: Nat, g: {Gc.Tree.words(y) == 2n+f : Nat}) -> Gc.Le(Gc.Tree.words(Gc.Tree.con{y, Gc.Tree.nil{}}), 2n+f):
  %Equal.sym(Nat, Gc.Tree.words(y), 2n+f, g) : Gc.Le(Nat.add(_, 0n), 2n+f)
  L.le([f], Nil{}, L.P{L.P{L.C{2n}, L.V{0n}}, L.C{0n}}, L.P{L.C{2n}, L.V{0n}}, {==})

def flag(d: Bool, +y: Gc.Tree, +f: Nat, g: {Gc.Tree.words(y) == 2n+f : Nat}) -> Gc.Le(Gc.Tree.words(Re.Flag.trees(d, y)), 2n+f):
  match d:
    case False{}:
      one(y, f, g)
    case True{}:
      one(y, f, g)

def give(+v: Fl.Val, fs: List<&2, Fl.Frame>, +good: K.Yes(Ss.Call.is_good(Ss.Give.call(v, fs)))) -> Gc.Le(Rd.Call.words(Ss.Give.call(v, fs)), 2n+Nat.add(Fs.Val.words(v, False{}), Fs.Frames.words(fs))):
  match fs:
    case Nil{}:
      two(Re.Tree.of(v), Re.Frames.tree(Nil{}), Fs.Val.words(v, False{}), 0n, value(v, K.and.r(Fl.Val.is_term(v), Re.is_good.value(v), good)), {==})
    case Con{Fl.Frame{+f, +hs}, +rest}:
      -t3 = Re.Frames.are_good(rest)
      +t2 = Ss.Way.suits(Fl.Way.frame{}, Fl.Val.con{v, hs})
      +t1 = Re.Val.is_good(Fl.Val.con{v, hs}, Re.Place.held{})
      +hv = K.and.r(t2, t1, K.and.l(t2 && t1, t3, good))
      +hf = K.and.r(t2 && t1, t3, good)
      two(Re.Tree.of(v), Re.Frames.tree(Con{Fl.Frame{f, hs}, rest}), Fs.Val.words(v, False{}), Fs.Frames.words(Con{Fl.Frame{f, hs}, rest}), value(v, Gl.held.good(v, hs, hv)), frames(Con{Fl.Frame{f, hs}, rest}, K.and.i(Re.is_good.held(hs), t3, Gl.held.rest(v, hs, hv), hf)))

def eval(+v: Fl.Val, +fs: List<&2, Fl.Frame>, +good: K.Yes(Ss.Call.is_good(Ss.Call.eval{v, fs}))) -> Gc.Le(Rd.Call.words(Ss.Call.eval{v, fs}), 2n+Nat.add(Fs.Val.words(v, False{}), Fs.Frames.words(fs))):
  two(Re.Tree.of(v), Re.Frames.tree(fs), Fs.Val.words(v, False{}), Fs.Frames.words(fs), value(v, K.and.r(Fl.Val.is_term(v), Re.is_good.value(v), K.and.l(Fl.Val.is_term(v) && Re.is_good.value(v), Re.Frames.are_good(fs), good))), frames(fs, K.and.r(Fl.Val.is_term(v) && Re.is_good.value(v), Re.Frames.are_good(fs), good)))

def fun(+d: Bool, +f: Nt.Fn, +cs: Fl.Val, +x: Fl.Val, +fs: List<&2, Fl.Frame>, +good: K.Yes(Ss.Call.is_good(Ss.block.fun(f, d, x, cs, fs)))) ->
  Gc.Le(Rd.Call.words(Ss.block.fun(f, d, x, cs, fs)), 2n+Nat.add(Nat.add(Fs.Val.words(Fl.Val.fun{f, cs}, False{}), Fs.Val.words(x, False{})), Fs.Frames.words(fs))):
  +t2 = Ss.Way.suits(Fl.Way.fun{d}, Fl.Val.con{x, cs})
  +t1 = Re.Val.is_good(Fl.Val.con{x, cs}, Re.Place.held{})
  +hv = K.and.r(t2, t1, K.and.l(t2 && t1, Re.Frames.are_good(fs), good))
  three(Re.Tree.of(Fl.Val.fun{f, cs}), Re.Tree.of(x), Re.Flag.trees(d, Re.Frames.tree(fs)), Fs.Val.words(Fl.Val.fun{f, cs}, False{}), Fs.Val.words(x, False{}), Fs.Frames.words(fs), value(Fl.Val.fun{f, cs}, Gl.held.rest(x, cs, hv)),
    value(x, Gl.held.good(x, cs, hv)), flag(d, Re.Frames.tree(fs), Fs.Frames.words(fs), frames(fs, K.and.r(t2 && t1, Re.Frames.are_good(fs), good))))

def append(vs: Fl.Val, +z: Gc.Tree, +h: K.Yes(Re.is_good.held(vs))) -> {words.append(vs, z) == add.words(vs, z) : Nat}:
  match vs:
    case Fl.Val.con{+a, +b}:
      +ha = Gl.held.good(a, b, h)
      +hb = K.and.r(Re.is_good.value(a), Re.is_good.held(b), h)
      %Equal.sym(Nat, Nat.add(Nat.add(Fs.Val.words(a, False{}), Fs.Val.words(b, True{})), Gc.Tree.words(z)), Nat.add(Fs.Val.words(a, False{}), add.words(b, z)), K.add.assoc(Fs.Val.words(a, False{}), Fs.Val.words(b, True{}), Gc.Tree.words(z))) : {Nat.add(Gc.Tree.words(Re.Tree.of(a)), words.append(b, z)) == _ : Nat}
      A.add.both(Gc.Tree.words(Re.Tree.of(a)), words.append(b, z), Fs.Val.words(a, False{}), add.words(b, z), value(a, ha), append(b, z, hb))
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.lab{_}:
      K.ff({words.append(vs, z) == add.words(vs, z) : Nat}, h)
    case Fl.Val.rfl{}:
      K.ff({words.append(vs, z) == add.words(vs, z) : Nat}, h)
    case Fl.Val.opq{}:
      K.ff({words.append(vs, z) == add.words(vs, z) : Nat}, h)
    case Fl.Val.tup{_, _, _}:
      K.ff({words.append(vs, z) == add.words(vs, z) : Nat}, h)
    case Fl.Val.ctor{_, _}:
      K.ff({words.append(vs, z) == add.words(vs, z) : Nat}, h)
    case Fl.Val.nat{_}:
      K.ff({words.append(vs, z) == add.words(vs, z) : Nat}, h)
    case Fl.Val.u32{_}:
      K.ff({words.append(vs, z) == add.words(vs, z) : Nat}, h)
    case Fl.Val.word{_, _}:
      K.ff({words.append(vs, z) == add.words(vs, z) : Nat}, h)
    case Fl.Val.odd{_}:
      K.ff({words.append(vs, z) == add.words(vs, z) : Nat}, h)
    case Fl.Val.fun{_, _}:
      K.ff({words.append(vs, z) == add.words(vs, z) : Nat}, h)
    case Fl.Val.exp{_, _}:
      K.ff({words.append(vs, z) == add.words(vs, z) : Nat}, h)

def run(+f: Nt.Fn, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +good: K.Yes(Ss.Call.is_good(Ss.Call.block{f, Fl.Way.run{}, vs, fs}))) -> Gc.Le(Rd.Call.words(Ss.Call.block{f, Fl.Way.run{}, vs, fs}), 2n+Nat.add(Fs.Val.words(vs, True{}), Fs.Frames.words(fs))):
  +t1 = Ss.Way.suits(Fl.Way.run{}, vs)
  +z = {Gc.Tree.con{Re.Frames.tree(fs), Gc.Tree.nil{}} : Gc.Tree}
  %Equal.sym(Nat, Rd.Call.words(Ss.Call.block{f, Fl.Way.run{}, vs, fs}), add.words(vs, z), append(vs, z, K.and.r(t1, Re.is_good.held(vs), K.and.l(t1 && Re.is_good.held(vs), Re.Frames.are_good(fs), good)))) : Gc.Le(_, 2n+Nat.add(Fs.Val.words(vs, True{}), Fs.Frames.words(fs)))
  L.le([Fs.Val.words(vs, True{}), Gc.Tree.words(z), Fs.Frames.words(fs)], [L.f.V3()], L.P{L.V{0n}, L.V{1n}}, L.P{L.C{2n}, L.P{L.V{0n}, L.V{2n}}}, (one(Re.Frames.tree(fs), Fs.Frames.words(fs), frames(fs, K.and.r(t1 && Re.is_good.held(vs), Re.Frames.are_good(fs), good))), {==}))

# The call that ends a block
# --------------------------

def good.as(+a: Ss.Call, +d: Ss.Call, e: {a == d : Ss.Call}, good: K.Yes(Ss.Call.is_good(d))) -> K.Yes(Ss.Call.is_good(a)):
  %Equal.sym(Ss.Call, a, d, e) : K.Yes(Ss.Call.is_good(_))
  good

def eval.call(b: Bool, v: Fl.Val, +fs: List<&2, Fl.Frame>, +good: K.Yes(Ss.Call.is_good(Ss.Eval.call(b, v, fs)))) -> Gc.Le(Rd.Call.words(Ss.Eval.call(b, v, fs)), 2n+Nat.add(Fs.Val.words(v, False{}), Fs.Frames.words(fs))):
  match b v:
    case True{} +v0:
      give(v0, fs, good)
    case False{} Fl.Val.lab{+k1}:
      eval(v, fs, good)
    case False{} Fl.Val.rfl{}:
      eval(v, fs, good)
    case False{} Fl.Val.opq{}:
      eval(v, fs, good)
    case False{} Fl.Val.tup{+q1, +a1, +b1}:
      eval(v, fs, good)
    case False{} Fl.Val.ctor{+k1, +vs1}:
      eval(v, fs, good)
    case False{} Fl.Val.nat{+n1}:
      eval(v, fs, good)
    case False{} Fl.Val.u32{+u1}:
      eval(v, fs, good)
    case False{} Fl.Val.word{+n1, +w1}:
      eval(v, fs, good)
    case False{} Fl.Val.odd{+k1}:
      eval(v, fs, good)
    case False{} Fl.Val.fun{+f1, +vs1}:
      eval(v, fs, good)
    case False{} Fl.Val.exp{+f1, +vs1}:
      +t1 = Ss.Way.suits(Fl.Way.exp{}, vs1)
      two(Re.Tree.of(Fl.Val.exp{f1, vs1}), Re.Frames.tree(fs), Fs.Val.words(Fl.Val.exp{f1, vs1}, False{}), Fs.Frames.words(fs), value(Fl.Val.exp{f1, vs1}, K.and.r(t1, Re.is_good.held(vs1), K.and.l(t1 && Re.is_good.held(vs1), Re.Frames.are_good(fs), good))), frames(fs, K.and.r(t1 && Re.is_good.held(vs1), Re.Frames.are_good(fs), good)))
    case False{} Fl.Val.nil{}:
      eval(v, fs, good)
    case False{} Fl.Val.con{+a1, +b1}:
      eval(v, fs, good)

def app.fun(f: Fl.Val, +x: Fl.Val, +d0: Bool, +fs: List<&2, Fl.Frame>, +d: Ss.Call, +e: {Ss.App.call(d0, f, x, fs) == Some{d} : Maybe<&2, Ss.Call>}, +good: K.Yes(Ss.Call.is_good(d))) -> le.words(d, f, x, fs):
  match f:
    case Fl.Val.lab{+k1}:
      K.none.some(Ss.Call, le.words(d, f, x, fs), d, e)
    case Fl.Val.rfl{}:
      K.none.some(Ss.Call, le.words(d, f, x, fs), d, e)
    case Fl.Val.opq{}:
      K.none.some(Ss.Call, le.words(d, f, x, fs), d, e)
    case Fl.Val.tup{+q1, +a1, +b1}:
      K.none.some(Ss.Call, le.words(d, f, x, fs), d, e)
    case Fl.Val.ctor{+k1, +vs1}:
      K.none.some(Ss.Call, le.words(d, f, x, fs), d, e)
    case Fl.Val.nat{+n1}:
      K.none.some(Ss.Call, le.words(d, f, x, fs), d, e)
    case Fl.Val.u32{+u1}:
      K.none.some(Ss.Call, le.words(d, f, x, fs), d, e)
    case Fl.Val.word{+n1, +w1}:
      K.none.some(Ss.Call, le.words(d, f, x, fs), d, e)
    case Fl.Val.odd{+k1}:
      K.none.some(Ss.Call, le.words(d, f, x, fs), d, e)
    case Fl.Val.fun{+f1, +vs1}:
      +t1 = Ss.block.fun(f1, d0, x, vs1, fs)
      %K.some.inj(Ss.Call, t1, d, e) : Gc.Le(Rd.Call.words(_), 2n+Nat.add(Nat.add(Fs.Val.words(f, False{}), Fs.Val.words(x, False{})), Fs.Frames.words(fs)))
      fun(d0, f1, vs1, x, fs, good.as(t1, d, K.some.inj(Ss.Call, t1, d, e), good))
    case Fl.Val.exp{+f1, +vs1}:
      K.none.some(Ss.Call, le.words(d, f, x, fs), d, e)
    case Fl.Val.nil{}:
      K.none.some(Ss.Call, le.words(d, f, x, fs), d, e)
    case Fl.Val.con{+a1, +b1}:
      K.none.some(Ss.Call, le.words(d, f, x, fs), d, e)

# LAW: the call at the end of a block holds the words that Flow counts there, and the bottom frame
def tail(s: Fl.State, +d: Ss.Call, +e: {Ss.Tail.call(s) == Some{d} : Maybe<&2, Ss.Call>}, +good: K.Yes(Ss.Call.is_good(d))) -> Gc.Le(Rd.Call.words(d), 2n+Fs.State.words(s)):
  match s:
    case Fl.State{Fl.Code.ret{+a}, +e0, +fs}:
      By.maybe(Fl.Val, Fl.Atom.val(e0, a), m => @+e2: {Maybe.map(&2, Fl.Val, Ss.Call, v => Ss.Give.call(v, fs), m) == Some{d} : Maybe<&2, Ss.Call>} -> Gc.Le(Rd.Call.words(d), 2n+Nat.add(Fs.Maybe.words(m, False{}), Fs.Frames.words(fs))), +e2 => K.none.some(Ss.Call, Gc.Le(Rd.Call.words(d), 2n+Nat.add(0n, Fs.Frames.words(fs))), d, e2), +v => +e2 => (+t1 = K.some.inj(Ss.Call, Ss.Give.call(v, fs), d, e2); (%t1 : Gc.Le(Rd.Call.words(_), 2n+Nat.add(Fs.Val.words(v, False{}), Fs.Frames.words(fs))); give(v, fs, good.as(Ss.Give.call(v, fs), d, t1, good)))))(e)
    case Fl.State{Fl.Code.eval{+a}, +e0, +fs}:
      By.maybe(Fl.Val, Fl.Atom.val(e0, a), m2 => @+e3: {Maybe.map(&2, Fl.Val, Ss.Call, +v2 => Ss.Eval.call(Fl.Val.is_data(v2), v2, fs), m2) == Some{d} : Maybe<&2, Ss.Call>} -> Gc.Le(Rd.Call.words(d), 2n+Nat.add(Fs.Maybe.words(m2, False{}), Fs.Frames.words(fs))), +e3 => K.none.some(Ss.Call, Gc.Le(Rd.Call.words(d), 2n+Nat.add(0n, Fs.Frames.words(fs))), d, e3), +v2 => +e3 => (+t2 = Ss.Eval.call(Fl.Val.is_data(v2), v2, fs); (%K.some.inj(Ss.Call, t2, d, e3) : Gc.Le(Rd.Call.words(_), 2n+Nat.add(Fs.Val.words(v2, False{}), Fs.Frames.words(fs))); eval.call(Fl.Val.is_data(v2), v2, fs, good.as(t2, d, K.some.inj(Ss.Call, t2, d, e3), good)))))(e)
    case Fl.State{Fl.Code.app{+d0, +a, +b}, +e0, +fs}:
      {\{Some: +f3 => \{Some: x => e6 => app.fun(f3, x, d0, fs, d, e6, good); \{None: e6 => K.none.some(Ss.Call, Gc.Le(Rd.Call.words(d), 2n+Nat.add(Nat.add(Fs.Val.words(f3, False{}), 0n), Fs.Frames.words(fs))), d, e6); \{}}}; \{None: m02 => e6 => K.none.some(Ss.Call, Gc.Le(Rd.Call.words(d), 2n+Nat.add(Nat.add(0n, Fs.Maybe.words(m02, False{})), Fs.Frames.words(fs))), d, e6); \{}}} : @m13: Maybe<&2, Fl.Val> -> @m23: Maybe<&2, Fl.Val> -> @+e6: {Maybe.bind(&2, Fl.Val, Ss.Call, m13, g2 => Maybe.bind(&2, Fl.Val, Ss.Call, m23, z => Ss.App.call(d0, g2, z, fs))) == Some{d} : Maybe<&2, Ss.Call>} -> Gc.Le(Rd.Call.words(d), 2n+Nat.add(Nat.add(Fs.Maybe.words(m13, False{}), Fs.Maybe.words(m23, False{})), Fs.Frames.words(fs)))}(Fl.Atom.val(e0, a), Fl.Atom.val(e0, b), e)
    case Fl.State{Fl.Code.apply{+t, +a, +b}, +e0, +fs}:
      {\{Some: +f2 => (+t6 = Fl.Val.is_term(f2); (+t5 = Re.is_good.value(f2); \{Some: +p => +e5 => (+t7 = Re.is_good.value(p); (+t4 = K.some.inj(Ss.Call, Ss.Call.apply{t, f2, p, fs}, d, e5); +t8 = good.as(Ss.Call.apply{t, f2, p, fs}, d, t4, good); (+t3 = K.and.l(t6 && t5 && t7, Re.Frames.are_good(fs), t8); (%t4 : Gc.Le(Rd.Call.words(_), 2n+Nat.add(Nat.add(Fs.Val.words(f2, False{}), Fs.Val.words(p, False{})), Fs.Frames.words(fs))); three(Re.Tree.of(f2), Re.Tree.of(p), Gc.Tree.con{Re.Frames.tree(fs), Gc.Tree.nil{}}, Fs.Val.words(f2, False{}), Fs.Val.words(p, False{}), Fs.Frames.words(fs), value(f2, K.and.r(t6, t5, K.and.l(t6 && t5, t7, t3))), value(p, K.and.r(t6 && t5, t7, t3)), one(Re.Frames.tree(fs), Fs.Frames.words(fs), frames(fs, K.and.r(t6 && t5 && t7, Re.Frames.are_good(fs), t8)))))))); \{None: e5 => K.none.some(Ss.Call, Gc.Le(Rd.Call.words(d), 2n+Nat.add(Nat.add(Fs.Val.words(f2, False{}), 0n), Fs.Frames.words(fs))), d, e5); \{}}})); \{None: m0 => e5 => K.none.some(Ss.Call, Gc.Le(Rd.Call.words(d), 2n+Nat.add(Nat.add(0n, Fs.Maybe.words(m0, False{})), Fs.Frames.words(fs))), d, e5); \{}}} : @m12: Maybe<&2, Fl.Val> -> @m22: Maybe<&2, Fl.Val> -> @+e5: {Maybe.bind(&2, Fl.Val, Ss.Call, m12, g => Maybe.map(&2, Fl.Val, Ss.Call, xs => Ss.Call.apply{t, g, xs, fs}, m22)) == Some{d} : Maybe<&2, Ss.Call>} -> Gc.Le(Rd.Call.words(d), 2n+Nat.add(Nat.add(Fs.Maybe.words(m12, False{}), Fs.Maybe.words(m22, False{})), Fs.Frames.words(fs)))}(Fl.Atom.val(e0, a), Fl.Atom.val(e0, b), e)
    case Fl.State{Fl.Code.jump{+f, +as}, +e0, +fs}:
      By.maybe(Fl.Val, Fl.Atom.vals(e0, as), m3 => @+e4: {Maybe.map(&2, Fl.Val, Ss.Call, vs => Ss.Call.block{f, Fl.Way.run{}, vs, fs}, m3) == Some{d} : Maybe<&2, Ss.Call>} -> Gc.Le(Rd.Call.words(d), 2n+Nat.add(Fs.Maybe.words(m3, True{}), Fs.Frames.words(fs))), +e4 => K.none.some(Ss.Call, Gc.Le(Rd.Call.words(d), 2n+Nat.add(0n, Fs.Frames.words(fs))), d, e4), +v3 => +e4 => (+t9 = K.some.inj(Ss.Call, Ss.Call.block{f, Fl.Way.run{}, v3, fs}, d, e4); (%t9 : Gc.Le(Rd.Call.words(_), 2n+Nat.add(Fs.Val.words(v3, True{}), Fs.Frames.words(fs))); run(f, v3, fs, good.as(Ss.Call.block{f, Fl.Way.run{}, v3, fs}, d, t9, good)))))(e)
    case Fl.State{Fl.Code.min{+a, +b}, +e0, +fs}:
      {\{Some: +u => \{Some: +v4 => +e7 => {\{Inl: \{Tuple: +j => (+t10 = Ss.Give.call(Fl.Val.lab{j}, fs); \{Tuple: +q => +_ => (%K.some.inj(Ss.Call, t10, d, (%q : {Ss.Min.call(_, fs) == Some{d} : Maybe<&2, Ss.Call>}; e7)) : Gc.Le(Rd.Call.words(_), 2n+Nat.add(Nat.add(Fs.Val.words(u, False{}), Fs.Val.words(v4, False{})), Fs.Frames.words(fs))); L.le([Fs.Val.words(u, False{}), Fs.Val.words(v4, False{}), Rd.Call.words(t10), Fs.Frames.words(fs)], [L.F{L.V{2n}, L.P{L.C{2n}, L.P{L.C{0n}, L.V{3n}}}}], L.V{2n}, L.P{L.C{2n}, L.P{L.P{L.V{0n}, L.V{1n}}, L.V{3n}}}, (give(Fl.Val.lab{j}, fs, good.as(t10, d, K.some.inj(Ss.Call, t10, d, (%q : {Ss.Min.call(_, fs) == Some{d} : Maybe<&2, Ss.Call>}; e7)), good)), {==}))); \{}}); \{}}; \{Inr: \{Tuple: q => _ => K.none.some(Ss.Call, le.words(d, u, v4, fs), d, (%q : {Ss.Min.call(_, fs) == Some{d} : Maybe<&2, Ss.Call>}; e7)); \{}}; \{}}} : @i2: Mt.Meet(Fl.Step.min(u, v4, Nil{}, Nil{}), Fl.Step.min(u, v4, Nil{}, Nil{}), Nil{}, Nil{}) -> le.words(d, u, v4, fs)}(Mt.meet(u, v4, Nil{}, Nil{})); \{None: e7 => K.none.some(Ss.Call, Gc.Le(Rd.Call.words(d), 2n+Nat.add(Nat.add(Fs.Val.words(u, False{}), 0n), Fs.Frames.words(fs))), d, e7); \{}}}; \{None: m03 => e7 => K.none.some(Ss.Call, Gc.Le(Rd.Call.words(d), 2n+Nat.add(Nat.add(0n, Fs.Maybe.words(m03, False{})), Fs.Frames.words(fs))), d, e7); \{}}} : @m14: Maybe<&2, Fl.Val> -> @m24: Maybe<&2, Fl.Val> -> @+e7: {Maybe.bind(&2, Fl.Val, Ss.Call, m14, x6 => Maybe.bind(&2, Fl.Val, Ss.Call, m24, z2 => Ss.Min.call(Fl.Step.min(x6, z2, Nil{}, Nil{}), fs))) == Some{d} : Maybe<&2, Ss.Call>} -> Gc.Le(Rd.Call.words(d), 2n+Nat.add(Nat.add(Fs.Maybe.words(m14, False{}), Fs.Maybe.words(m24, False{})), Fs.Frames.words(fs)))}(Fl.Atom.val(e0, a), Fl.Atom.val(e0, b), e)
    case Fl.State{Fl.Code.push{+x0, +x1, +x2}, +e0, +fs}:
      some.Le(d, s, e)
    case Fl.State{Fl.Code.open{+x0, +x1}, +e0, +fs}:
      some.Le(d, s, e)
    case Fl.State{Fl.Code.split{+x0, +x1, +x2}, +e0, +fs}:
      some.Le(d, s, e)
    case Fl.State{Fl.Code.unpair{+x0, +x1}, +e0, +fs}:
      some.Le(d, s, e)
    case Fl.State{Fl.Code.pair{+x0, +x1, +x2}, +e0, +fs}:
      some.Le(d, s, e)
    case Fl.State{Fl.Code.data{+x0, +x1}, +e0, +fs}:
      some.Le(d, s, e)
    case Fl.State{Fl.Code.rfl{+x0, +x1}, +e0, +fs}:
      some.Le(d, s, e)
    case Fl.State{Fl.Code.mat{+x0, +x1, +x2, +x3}, +e0, +fs}:
      some.Le(d, s, e)
    case Fl.State{Fl.Code.norm{+x0, +x1}, +e0, +fs}:
      some.Le(d, s, e)
    case Fl.State{Fl.Code.arm{+x0, +x1, +x2, +x3, +x4, +x5}, +e0, +fs}:
      some.Le(d, s, e)
    case Fl.State{Fl.Code.more{+x0, +x1, +x2}, +e0, +fs}:
      some.Le(d, s, e)
    case Fl.State{Fl.Code.num{+x0, +x1, +x2, +x3}, +e0, +fs}:
      some.Le(d, s, e)
    case Fl.State{Fl.Code.test{+x0, +x1, +x2, +x3, +x4}, +e0, +fs}:
      some.Le(d, s, e)
    case Fl.State{Fl.Code.len{+x0, +x1, +x2}, +e0, +fs}:
      some.Le(d, s, e)
    case Fl.State{Fl.Code.at{+x0, +x1, +x2, +x3, +x4}, +e0, +fs}:
      some.Le(d, s, e)
    case Fl.State{Fl.Code.put{+x0, +x1, +x2, +x3, +x4, +x5}, +e0, +fs}:
      some.Le(d, s, e)
    case Fl.State{Fl.Code.stuck{}, +e0, +fs}:
      some.Le(d, s, e)
    case Fl.State{Fl.Code.op{Fl.Op.tup{+x0, +x1, +x2}, +c1}, +e0, +fs}:
      some.Le(d, s, e)
    case Fl.State{Fl.Code.op{Fl.Op.con{+x0, +x1}, +c1}, +e0, +fs}:
      some.Le(d, s, e)
    case Fl.State{Fl.Code.op{Fl.Op.ctor{+x0, +x1}, +c1}, +e0, +fs}:
      some.Le(d, s, e)
    case Fl.State{Fl.Code.op{Fl.Op.fun{+x0, +x1}, +c1}, +e0, +fs}:
      some.Le(d, s, e)
    case Fl.State{Fl.Code.op{Fl.Op.exp{+x0, +x1}, +c1}, +e0, +fs}:
      some.Le(d, s, e)
    case Fl.State{Fl.Code.op{Fl.Op.prim{+x0, +x1, +x2}, +c1}, +e0, +fs}:
      some.Le(d, s, e)
    case Fl.State{Fl.Code.op{Fl.Op.pick{+x0, +x1, +x2, +x3, +x4}, +c1}, +e0, +fs}:
      some.Le(d, s, e)
    case Fl.State{Fl.Code.op{Fl.Op.whole{+x0}, +c1}, +e0, +fs}:
      some.Le(d, s, e)
