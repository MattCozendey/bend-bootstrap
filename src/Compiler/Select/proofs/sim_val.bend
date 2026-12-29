# selection: the word of a value
# ==============================
#
# A word that holds a value has one form (Tree.word), and each test of it says what Flow
# says of the value.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Program/impl.bend as Pg
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/arr_hold.bend as Ah
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh

# Words
# -----

# where a tree is: a cell at the address a, or, when it is an array, perhaps a flat one: the
# version a from the element s on, of 2^k elements, or of 2^(1+k); u: the bit of one owner of the word
type Ad is Data:
  Ad{a: Nat, s: Nat, k: Nat, flat: Bool, u: Bool}

def Ad.a(p: Ad) -> Nat:
  match p:
    case Ad{a, _, _, _, _}:
      a

def Ad.u(p: Ad) -> Bool:
  match p:
    case Ad{_, _, _, _, u}:
      u

def Ad.cell(a: Nat) -> Ad:
  Ad{a, 0n, 0n, False{}, False{}}

def Ad.ptr(a: Nat, u: Bool) -> Ad:
  Ad{a, 0n, 0n, False{}, u}

# w, or the flat array at p for a tree of the kind t
def Ad.word(t: Sl.Tree, p: Ad, w: Nt.Wd) -> Nt.Wd:
  match t p:
    case Sl.Tree.none{} _:
      w
    case Sl.Tree.leaf{} Ad{a, s, _, True{}, u}:
      Nt.Wd.arr{a, s, 0n, u}
    case Sl.Tree.node{} Ad{a, s, k, True{}, u}:
      Nt.Wd.arr{a, s, 1n+k, u}
    case _ _:
      w

# a cell of the kind t can be such an array when it is Data
def Cell.word(t: Nt.Cell, +d: Bool, +p: Ad) -> Nt.Wd:
  match t:
    case Nt.Cell.ctor{+k, +n}:
      Ad.word(Sl.Tree.if(d, Sl.Tree.of(k, n)), p, Nt.Wd.ptr{Nt.Cell.ctor{k, n}, d, Ad.a(p), Ad.u(p)})
    case t0:
      Nt.Wd.ptr{t0, d, Ad.a(p), Ad.u(p)}

# the word that holds the tree z
def Tree.word(z: Gc.Tree, p: Ad) -> Nt.Wd:
  match z:
    case Gc.Tree.leaf{w}:
      w
    case Gc.Tree.cell{t, d, _}:
      Cell.word(t, d, p)
    case _:
      Nt.Wd.none{}

# the same when it is a cell
def Tree.cell(z: Gc.Tree, a: Nat, u: Bool) -> Nt.Wd:
  match z:
    case Gc.Tree.leaf{w}:
      w
    case Gc.Tree.cell{t, d, _}:
      Nt.Wd.ptr{t, d, a, u}
    case _:
      Nt.Wd.none{}

def Val.cell(v: Fl.Val, a: Nat, u: Bool) -> Nt.Wd:
  Tree.cell(Re.Tree.of(v), a, u)

# what holds for a cell and for a flat array holds for the word at p
def either(-P: @-w: Nt.Wd -> Data, t: Sl.Tree, p: Ad, +w: Nt.Wd, one: P(w), two: @+a: Nat -> @+s: Nat -> @+k: Nat -> @+u: Bool -> P(Nt.Wd.arr{a, s, k, u})) -> P(Ad.word(t, p, w)):
  match t p:
    case Sl.Tree.none{} _:
      one
    case Sl.Tree.leaf{} Ad{+a, +s, _, True{}, +u}:
      two(a, s, 0n, u)
    case Sl.Tree.node{} Ad{+a, +s, +k, True{}, +u}:
      two(a, s, 1n+k, u)
    case Sl.Tree.leaf{} Ad{_, _, _, False{}, _}:
      one
    case Sl.Tree.node{} Ad{_, _, _, False{}, _}:
      one

def Val.word(v: Fl.Val, a: Ad) -> Nt.Wd:
  Tree.word(Re.Tree.of(v), a)

def leaf.eq(+m: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +u: Nt.Wd, +w: Nt.Wd, h: Gc.Holds(Gc.Tree.leaf{u}, m, new, old, w)) -> {w == u : Nt.Wd}:
  (e, _) = h
  Equal.sym(Nt.Wd, u, w, e)

def leaf.word(h: Ss.Here, +u: Nt.Wd, +w: Nt.Wd, holds: Ss.Here.holds(h, Gc.Tree.leaf{u}, w)) -> {w == u : Nt.Wd}:
  match h:
    case Ss.Here{+m, _, _, +new, +old}:
      leaf.eq(m, new, old, u, w, Ah.leaf(u, m, new, old, w, holds))

# what is known of the word w at p
def Is.word(+t: Nt.Cell, +d: Bool, +w: Nt.Wd) -> Data:
  Hp.Ex(Ad, p => {w == Cell.word(t, d, p) : Nt.Wd})

def word.at(t: Sl.Tree, +a: Nat, +u: Bool, +w: Nt.Wd) -> {w == Ad.word(t, Ad.ptr(a, u), w) : Nt.Wd}:
  match t:
    case Sl.Tree.none{}:
      {==}
    case Sl.Tree.leaf{}:
      {==}
    case Sl.Tree.node{}:
      {==}

def cell.at(t: Nt.Cell, +d: Bool, +a: Nat, +u: Bool) -> {Nt.Wd.ptr{t, d, a, u} == Cell.word(t, d, Ad.ptr(a, u)) : Nt.Wd}:
  match t:
    case Nt.Cell.ctor{+k, +n}:
      word.at(Sl.Tree.if(d, Sl.Tree.of(k, n)), a, u, Nt.Wd.ptr{Nt.Cell.ctor{k, n}, d, a, u})
    case Nt.Cell.pair{_}:
      {==}
    case Nt.Cell.con{}:
      {==}
    case Nt.Cell.fun{}:
      {==}
    case Nt.Cell.exp{}:
      {==}
    case Nt.Cell.frame{}:
      {==}

def flat.at(k: Nat, +a: Nat, +s: Nat, +u: Bool) -> Is.word(Ah.Cell.flat(k), True{}, Nt.Wd.arr{a, s, k, u}):
  match k:
    case 0n:
      (Ad{a, s, 0n, True{}, u}, {==})
    case 1n+(+p):
      (Ad{a, s, p, True{}, u}, {==})

def flat.of(+k: Nat, +a: Nat, +s: Nat, +u: Bool, +t: Nt.Cell, +d: Bool, h: Gc.And({t == Ah.Cell.flat(k) : Nt.Cell}, {d == True{} : Bool})) -> Is.word(t, d, Nt.Wd.arr{a, s, k, u}):
  (et, ed) = h
  %Equal.sym(Nt.Cell, t, Ah.Cell.flat(k), et) : Is.word(_, d, Nt.Wd.arr{a, s, k, u})
  %Equal.sym(Bool, d, True{}, ed) : Is.word(Ah.Cell.flat(k), _, Nt.Wd.arr{a, s, k, u})
  flat.at(k, a, s, u)

def flat.word(+t: Nt.Cell, +d: Bool, +zs: Gc.Tree, +m: List<&2, Nt.Wd>, +w: Nt.Wd, h: Ah.Flat(Gc.Tree.cell{t, d, zs}, m, w)) -> Is.word(t, d, w):
  (+ds, (+a, (+s, (+k, (+u, (e, (_, r))))))) = h
  %Equal.sym(Nt.Wd, w, Nt.Wd.arr{a, s, k, u}, e) : Is.word(t, d, _)
  flat.of(k, a, s, u, t, d, Ah.arr.shape(ds, a, s, k, t, d, zs, r))

def ptr.word(+t: Nt.Cell, +d: Bool, +w: Nt.Wd, h: Hp.Ex(Nat, a => Hp.Ex(Bool, u => {w == Nt.Wd.ptr{t, d, a, u} : Nt.Wd}))) -> Is.word(t, d, w):
  (+a, (+u, e)) = h
  (Ad.ptr(a, u), Equal.trans(Nt.Wd, w, Nt.Wd.ptr{t, d, a, u}, Cell.word(t, d, Ad.ptr(a, u)), e, cell.at(t, d, a, u)))

def open.word(+t: Nt.Cell, +d: Bool, +zs: Gc.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +w: Nt.Wd, h: Gc.Alt(Ah.Flat(Gc.Tree.cell{t, d, zs}, m, w), Ah.Cell(t, d, zs, m, new, old, w))) -> Is.word(t, d, w):
  match h:
    case Inl{f}:
      flat.word(t, d, zs, m, w, f)
    case Inr{c}:
      ptr.word(t, d, w, Ah.pointer(t, d, zs, m, new, old, w, c))

def cell.word(h: Ss.Here, +t: Nt.Cell, +d: Bool, +zs: Gc.Tree, +w: Nt.Wd, holds: Ss.Here.holds(h, Gc.Tree.cell{t, d, zs}, w)) -> Is.word(t, d, w):
  match h:
    case Ss.Here{+m, _, _, +new, +old}:
      open.word(t, d, zs, m, new, old, w, Ah.open(t, d, zs, m, new, old, w, holds))

def tree.word(z: Gc.Tree, +h: Ss.Here, +w: Nt.Wd, value: Ss.T(Sh.Is.value(z)), +holds: Ss.Here.holds(h, z, w)) -> Hp.Ex(Ad, a => {w == Tree.word(z, a) : Nt.Wd}):
  match z:
    case Gc.Tree.leaf{+u}:
      (Ad.cell(0n), leaf.word(h, u, w, holds))
    case Gc.Tree.cell{+t, +d, +zs}:
      cell.word(h, t, d, zs, w, holds)
    case Gc.Tree.nil{}:
      K.ff(Hp.Ex(Ad, a => {w == Tree.word(Gc.Tree.nil{}, a) : Nt.Wd}), value)
    case Gc.Tree.con{+x, +xs}:
      K.ff(Hp.Ex(Ad, a => {w == Tree.word(Gc.Tree.con{x, xs}, a) : Nt.Wd}), value)

# Tests
# -----
#
# Each one for the value v of a term.

# v is a thunk
def Is.exp(v: Fl.Val) -> Bool:
  match v:
    case Fl.Val.exp{_, _}:
      True{}
    case _:
      False{}

# v is a function
def Is.fun(v: Fl.Val) -> Bool:
  match v:
    case Fl.Val.fun{_, _}:
      True{}
    case _:
      False{}

# v is the proof of an equality
def Is.rfl(v: Fl.Val) -> Bool:
  match v:
    case Fl.Val.rfl{}:
      True{}
    case _:
      False{}

# v is a label
def Is.label(v: Fl.Val) -> Bool:
  match v:
    case Fl.Val.lab{_}:
      True{}
    case _:
      False{}

# v is the label k
def Is.lab(v: Fl.Val, k: List<&2, Word(8n)>) -> Bool:
  match v:
    case Fl.Val.lab{j}:
      Sd.Name.is_eq(j, k)
    case _:
      False{}

# the next Nat of v fits in a word too
def Is.small(v: Fl.Val) -> Bool:
  match v:
    case Fl.Val.nat{n}:
      Bool.not(Nt.Nat.is_top(n))
    case _:
      False{}

# v is a constructor
def Is.ctor(v: Fl.Val) -> Bool:
  match v:
    case Fl.Val.ctor{_, _}:
      True{}
    case Fl.Val.nat{_}:
      True{}
    case Fl.Val.u32{_}:
      True{}
    case Fl.Val.word{_, _}:
      True{}
    case _:
      False{}

def test.exp.ctor(n: Nat, +k: List<&2, Word(8n)>, +d: Bool, +xs: Gc.Tree, +a: Ad, +y: Nt.Wd) -> {Nt.Test.run(Nt.Test.exp{}, Tree.word(Re.Ctor.tree(n, k, d, xs), a), y) == Some{False{}} : Maybe<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      either(w => {Nt.Test.run(Nt.Test.exp{}, w, y) == Some{False{}} : Maybe<&2, Bool>}, Sl.Tree.if(d, Sl.Tree.of(k, 1n+p)), a, Nt.Wd.ptr{Nt.Cell.ctor{k, 1n+p}, d, Ad.a(a), Ad.u(a)}, {==}, +b => +s => +j => +u0 => {==})

def test.exp.fun(n: Nat, +f: Nt.Fn, +xs: Gc.Tree, +a: Ad, +y: Nt.Wd) -> {Nt.Test.run(Nt.Test.exp{}, Tree.word(Re.Held.tree(n, Nt.Wd.fun{f}, Nt.Cell.fun{}, f, xs), a), y) == Some{False{}} : Maybe<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def test.exp.exp(n: Nat, +f: Nt.Fn, +xs: Gc.Tree, +a: Ad, +y: Nt.Wd) -> {Nt.Test.run(Nt.Test.exp{}, Tree.word(Re.Held.tree(n, Nt.Wd.exp{f}, Nt.Cell.exp{}, f, xs), a), y) == Some{True{}} : Maybe<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def test.exp(v: Fl.Val, +a: Ad, +y: Nt.Wd, term: Ss.T(Fl.Val.is_term(v))) -> {Nt.Test.run(Nt.Test.exp{}, Val.word(v, a), y) == Some{Is.exp(v)} : Maybe<&2, Bool>}:
  match v:
    case Fl.Val.lab{+k}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{+q, +x, +z}:
      {==}
    case Fl.Val.ctor{+k, +vs}:
      test.exp.ctor(Fl.Val.length(vs), k, Fl.Val.is_data(Fl.Val.ctor{k, vs}), Re.Val.tree(vs, True{}), a, y)
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(+n)}:
      {==}
    case Fl.Val.u32{U32{+u}}:
      {==}
    case Fl.Val.word{0n, +w}:
      {==}
    case Fl.Val.word{1n+(+n), WCon{+b, +t}}:
      {==}
    case Fl.Val.odd{+k}:
      K.ff({Nt.Test.run(Nt.Test.exp{}, Val.word(Fl.Val.odd{k}, a), y) == Some{Is.exp(Fl.Val.odd{k})} : Maybe<&2, Bool>}, term)
    case Fl.Val.fun{+f, +vs}:
      test.exp.fun(Fl.Val.length(vs), f, Re.Val.tree(vs, True{}), a, y)
    case Fl.Val.exp{+f, +vs}:
      test.exp.exp(Fl.Val.length(vs), f, Re.Val.tree(vs, True{}), a, y)
    case Fl.Val.nil{}:
      K.ff({Nt.Test.run(Nt.Test.exp{}, Val.word(Fl.Val.nil{}, a), y) == Some{Is.exp(Fl.Val.nil{})} : Maybe<&2, Bool>}, term)
    case Fl.Val.con{+x, +z}:
      K.ff({Nt.Test.run(Nt.Test.exp{}, Val.word(Fl.Val.con{x, z}, a), y) == Some{Is.exp(Fl.Val.con{x, z})} : Maybe<&2, Bool>}, term)

def test.fun.ctor(n: Nat, +k: List<&2, Word(8n)>, +d: Bool, +xs: Gc.Tree, +a: Ad, +y: Nt.Wd) -> {Nt.Test.run(Nt.Test.fun{}, Tree.word(Re.Ctor.tree(n, k, d, xs), a), y) == Some{False{}} : Maybe<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      either(w => {Nt.Test.run(Nt.Test.fun{}, w, y) == Some{False{}} : Maybe<&2, Bool>}, Sl.Tree.if(d, Sl.Tree.of(k, 1n+p)), a, Nt.Wd.ptr{Nt.Cell.ctor{k, 1n+p}, d, Ad.a(a), Ad.u(a)}, {==}, +b => +s => +j => +u0 => {==})

def test.fun.fun(n: Nat, +f: Nt.Fn, +xs: Gc.Tree, +a: Ad, +y: Nt.Wd) -> {Nt.Test.run(Nt.Test.fun{}, Tree.word(Re.Held.tree(n, Nt.Wd.fun{f}, Nt.Cell.fun{}, f, xs), a), y) == Some{True{}} : Maybe<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def test.fun.exp(n: Nat, +f: Nt.Fn, +xs: Gc.Tree, +a: Ad, +y: Nt.Wd) -> {Nt.Test.run(Nt.Test.fun{}, Tree.word(Re.Held.tree(n, Nt.Wd.exp{f}, Nt.Cell.exp{}, f, xs), a), y) == Some{False{}} : Maybe<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def test.fun(v: Fl.Val, +a: Ad, +y: Nt.Wd, term: Ss.T(Fl.Val.is_term(v))) -> {Nt.Test.run(Nt.Test.fun{}, Val.word(v, a), y) == Some{Is.fun(v)} : Maybe<&2, Bool>}:
  match v:
    case Fl.Val.lab{+k}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{+q, +x, +z}:
      {==}
    case Fl.Val.ctor{+k, +vs}:
      test.fun.ctor(Fl.Val.length(vs), k, Fl.Val.is_data(Fl.Val.ctor{k, vs}), Re.Val.tree(vs, True{}), a, y)
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(+n)}:
      {==}
    case Fl.Val.u32{U32{+u}}:
      {==}
    case Fl.Val.word{0n, +w}:
      {==}
    case Fl.Val.word{1n+(+n), WCon{+b, +t}}:
      {==}
    case Fl.Val.odd{+k}:
      K.ff({Nt.Test.run(Nt.Test.fun{}, Val.word(Fl.Val.odd{k}, a), y) == Some{Is.fun(Fl.Val.odd{k})} : Maybe<&2, Bool>}, term)
    case Fl.Val.fun{+f, +vs}:
      test.fun.fun(Fl.Val.length(vs), f, Re.Val.tree(vs, True{}), a, y)
    case Fl.Val.exp{+f, +vs}:
      test.fun.exp(Fl.Val.length(vs), f, Re.Val.tree(vs, True{}), a, y)
    case Fl.Val.nil{}:
      K.ff({Nt.Test.run(Nt.Test.fun{}, Val.word(Fl.Val.nil{}, a), y) == Some{Is.fun(Fl.Val.nil{})} : Maybe<&2, Bool>}, term)
    case Fl.Val.con{+x, +z}:
      K.ff({Nt.Test.run(Nt.Test.fun{}, Val.word(Fl.Val.con{x, z}, a), y) == Some{Is.fun(Fl.Val.con{x, z})} : Maybe<&2, Bool>}, term)

def test.rfl.ctor(n: Nat, +k: List<&2, Word(8n)>, +d: Bool, +xs: Gc.Tree, +a: Ad, +y: Nt.Wd) -> {Nt.Test.run(Nt.Test.rfl{}, Tree.word(Re.Ctor.tree(n, k, d, xs), a), y) == Some{False{}} : Maybe<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      either(w => {Nt.Test.run(Nt.Test.rfl{}, w, y) == Some{False{}} : Maybe<&2, Bool>}, Sl.Tree.if(d, Sl.Tree.of(k, 1n+p)), a, Nt.Wd.ptr{Nt.Cell.ctor{k, 1n+p}, d, Ad.a(a), Ad.u(a)}, {==}, +b => +s => +j => +u0 => {==})

def test.rfl.fun(n: Nat, +f: Nt.Fn, +xs: Gc.Tree, +a: Ad, +y: Nt.Wd) -> {Nt.Test.run(Nt.Test.rfl{}, Tree.word(Re.Held.tree(n, Nt.Wd.fun{f}, Nt.Cell.fun{}, f, xs), a), y) == Some{False{}} : Maybe<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def test.rfl.exp(n: Nat, +f: Nt.Fn, +xs: Gc.Tree, +a: Ad, +y: Nt.Wd) -> {Nt.Test.run(Nt.Test.rfl{}, Tree.word(Re.Held.tree(n, Nt.Wd.exp{f}, Nt.Cell.exp{}, f, xs), a), y) == Some{False{}} : Maybe<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def test.rfl(v: Fl.Val, +a: Ad, +y: Nt.Wd, term: Ss.T(Fl.Val.is_term(v))) -> {Nt.Test.run(Nt.Test.rfl{}, Val.word(v, a), y) == Some{Is.rfl(v)} : Maybe<&2, Bool>}:
  match v:
    case Fl.Val.lab{+k}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{+q, +x, +z}:
      {==}
    case Fl.Val.ctor{+k, +vs}:
      test.rfl.ctor(Fl.Val.length(vs), k, Fl.Val.is_data(Fl.Val.ctor{k, vs}), Re.Val.tree(vs, True{}), a, y)
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(+n)}:
      {==}
    case Fl.Val.u32{U32{+u}}:
      {==}
    case Fl.Val.word{0n, +w}:
      {==}
    case Fl.Val.word{1n+(+n), WCon{+b, +t}}:
      {==}
    case Fl.Val.odd{+k}:
      K.ff({Nt.Test.run(Nt.Test.rfl{}, Val.word(Fl.Val.odd{k}, a), y) == Some{Is.rfl(Fl.Val.odd{k})} : Maybe<&2, Bool>}, term)
    case Fl.Val.fun{+f, +vs}:
      test.rfl.fun(Fl.Val.length(vs), f, Re.Val.tree(vs, True{}), a, y)
    case Fl.Val.exp{+f, +vs}:
      test.rfl.exp(Fl.Val.length(vs), f, Re.Val.tree(vs, True{}), a, y)
    case Fl.Val.nil{}:
      K.ff({Nt.Test.run(Nt.Test.rfl{}, Val.word(Fl.Val.nil{}, a), y) == Some{Is.rfl(Fl.Val.nil{})} : Maybe<&2, Bool>}, term)
    case Fl.Val.con{+x, +z}:
      K.ff({Nt.Test.run(Nt.Test.rfl{}, Val.word(Fl.Val.con{x, z}, a), y) == Some{Is.rfl(Fl.Val.con{x, z})} : Maybe<&2, Bool>}, term)

def test.label.ctor(n: Nat, +k: List<&2, Word(8n)>, +d: Bool, +xs: Gc.Tree, +a: Ad, +y: Nt.Wd) -> {Nt.Test.run(Nt.Test.is_lab{}, Tree.word(Re.Ctor.tree(n, k, d, xs), a), y) == Some{False{}} : Maybe<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      either(w => {Nt.Test.run(Nt.Test.is_lab{}, w, y) == Some{False{}} : Maybe<&2, Bool>}, Sl.Tree.if(d, Sl.Tree.of(k, 1n+p)), a, Nt.Wd.ptr{Nt.Cell.ctor{k, 1n+p}, d, Ad.a(a), Ad.u(a)}, {==}, +b => +s => +j => +u0 => {==})

def test.label.fun(n: Nat, +f: Nt.Fn, +xs: Gc.Tree, +a: Ad, +y: Nt.Wd) -> {Nt.Test.run(Nt.Test.is_lab{}, Tree.word(Re.Held.tree(n, Nt.Wd.fun{f}, Nt.Cell.fun{}, f, xs), a), y) == Some{False{}} : Maybe<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def test.label.exp(n: Nat, +f: Nt.Fn, +xs: Gc.Tree, +a: Ad, +y: Nt.Wd) -> {Nt.Test.run(Nt.Test.is_lab{}, Tree.word(Re.Held.tree(n, Nt.Wd.exp{f}, Nt.Cell.exp{}, f, xs), a), y) == Some{False{}} : Maybe<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def test.label(v: Fl.Val, +a: Ad, +y: Nt.Wd, term: Ss.T(Fl.Val.is_term(v))) -> {Nt.Test.run(Nt.Test.is_lab{}, Val.word(v, a), y) == Some{Is.label(v)} : Maybe<&2, Bool>}:
  match v:
    case Fl.Val.lab{+k}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{+q, +x, +z}:
      {==}
    case Fl.Val.ctor{+k, +vs}:
      test.label.ctor(Fl.Val.length(vs), k, Fl.Val.is_data(Fl.Val.ctor{k, vs}), Re.Val.tree(vs, True{}), a, y)
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(+n)}:
      {==}
    case Fl.Val.u32{U32{+u}}:
      {==}
    case Fl.Val.word{0n, +w}:
      {==}
    case Fl.Val.word{1n+(+n), WCon{+b, +t}}:
      {==}
    case Fl.Val.odd{+k}:
      K.ff({Nt.Test.run(Nt.Test.is_lab{}, Val.word(Fl.Val.odd{k}, a), y) == Some{Is.label(Fl.Val.odd{k})} : Maybe<&2, Bool>}, term)
    case Fl.Val.fun{+f, +vs}:
      test.label.fun(Fl.Val.length(vs), f, Re.Val.tree(vs, True{}), a, y)
    case Fl.Val.exp{+f, +vs}:
      test.label.exp(Fl.Val.length(vs), f, Re.Val.tree(vs, True{}), a, y)
    case Fl.Val.nil{}:
      K.ff({Nt.Test.run(Nt.Test.is_lab{}, Val.word(Fl.Val.nil{}, a), y) == Some{Is.label(Fl.Val.nil{})} : Maybe<&2, Bool>}, term)
    case Fl.Val.con{+x, +z}:
      K.ff({Nt.Test.run(Nt.Test.is_lab{}, Val.word(Fl.Val.con{x, z}, a), y) == Some{Is.label(Fl.Val.con{x, z})} : Maybe<&2, Bool>}, term)

def test.lab.ctor(n: Nat, +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +d: Bool, +xs: Gc.Tree, +a: Ad, +y: Nt.Wd) -> {Nt.Test.run(Nt.Test.lab{j}, Tree.word(Re.Ctor.tree(n, k, d, xs), a), y) == Some{False{}} : Maybe<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      either(w => {Nt.Test.run(Nt.Test.lab{j}, w, y) == Some{False{}} : Maybe<&2, Bool>}, Sl.Tree.if(d, Sl.Tree.of(k, 1n+p)), a, Nt.Wd.ptr{Nt.Cell.ctor{k, 1n+p}, d, Ad.a(a), Ad.u(a)}, {==}, +b => +s => +j => +u0 => {==})

def test.lab.fun(n: Nat, +j: List<&2, Word(8n)>, +f: Nt.Fn, +xs: Gc.Tree, +a: Ad, +y: Nt.Wd) -> {Nt.Test.run(Nt.Test.lab{j}, Tree.word(Re.Held.tree(n, Nt.Wd.fun{f}, Nt.Cell.fun{}, f, xs), a), y) == Some{False{}} : Maybe<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def test.lab.exp(n: Nat, +j: List<&2, Word(8n)>, +f: Nt.Fn, +xs: Gc.Tree, +a: Ad, +y: Nt.Wd) -> {Nt.Test.run(Nt.Test.lab{j}, Tree.word(Re.Held.tree(n, Nt.Wd.exp{f}, Nt.Cell.exp{}, f, xs), a), y) == Some{False{}} : Maybe<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def test.lab(v: Fl.Val, +j: List<&2, Word(8n)>, +a: Ad, +y: Nt.Wd, term: Ss.T(Fl.Val.is_term(v))) -> {Nt.Test.run(Nt.Test.lab{j}, Val.word(v, a), y) == Some{Is.lab(v, j)} : Maybe<&2, Bool>}:
  match v:
    case Fl.Val.lab{+k}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{+q, +x, +z}:
      {==}
    case Fl.Val.ctor{+k, +vs}:
      test.lab.ctor(Fl.Val.length(vs), j, k, Fl.Val.is_data(Fl.Val.ctor{k, vs}), Re.Val.tree(vs, True{}), a, y)
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(+n)}:
      {==}
    case Fl.Val.u32{U32{+u}}:
      {==}
    case Fl.Val.word{0n, +w}:
      {==}
    case Fl.Val.word{1n+(+n), WCon{+b, +t}}:
      {==}
    case Fl.Val.odd{+k}:
      K.ff({Nt.Test.run(Nt.Test.lab{j}, Val.word(Fl.Val.odd{k}, a), y) == Some{Is.lab(Fl.Val.odd{k}, j)} : Maybe<&2, Bool>}, term)
    case Fl.Val.fun{+f, +vs}:
      test.lab.fun(Fl.Val.length(vs), j, f, Re.Val.tree(vs, True{}), a, y)
    case Fl.Val.exp{+f, +vs}:
      test.lab.exp(Fl.Val.length(vs), j, f, Re.Val.tree(vs, True{}), a, y)
    case Fl.Val.nil{}:
      K.ff({Nt.Test.run(Nt.Test.lab{j}, Val.word(Fl.Val.nil{}, a), y) == Some{Is.lab(Fl.Val.nil{}, j)} : Maybe<&2, Bool>}, term)
    case Fl.Val.con{+x, +z}:
      K.ff({Nt.Test.run(Nt.Test.lab{j}, Val.word(Fl.Val.con{x, z}, a), y) == Some{Is.lab(Fl.Val.con{x, z}, j)} : Maybe<&2, Bool>}, term)

def test.small.ctor(n: Nat, +k: List<&2, Word(8n)>, +d: Bool, +xs: Gc.Tree, +a: Ad, +y: Nt.Wd) -> {Nt.Test.run(Nt.Test.small{}, Tree.word(Re.Ctor.tree(n, k, d, xs), a), y) == Some{False{}} : Maybe<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      either(w => {Nt.Test.run(Nt.Test.small{}, w, y) == Some{False{}} : Maybe<&2, Bool>}, Sl.Tree.if(d, Sl.Tree.of(k, 1n+p)), a, Nt.Wd.ptr{Nt.Cell.ctor{k, 1n+p}, d, Ad.a(a), Ad.u(a)}, {==}, +b => +s => +j => +u0 => {==})

def test.small.fun(n: Nat, +f: Nt.Fn, +xs: Gc.Tree, +a: Ad, +y: Nt.Wd) -> {Nt.Test.run(Nt.Test.small{}, Tree.word(Re.Held.tree(n, Nt.Wd.fun{f}, Nt.Cell.fun{}, f, xs), a), y) == Some{False{}} : Maybe<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def test.small.exp(n: Nat, +f: Nt.Fn, +xs: Gc.Tree, +a: Ad, +y: Nt.Wd) -> {Nt.Test.run(Nt.Test.small{}, Tree.word(Re.Held.tree(n, Nt.Wd.exp{f}, Nt.Cell.exp{}, f, xs), a), y) == Some{False{}} : Maybe<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def test.small(v: Fl.Val, +a: Ad, +y: Nt.Wd, term: Ss.T(Fl.Val.is_term(v))) -> {Nt.Test.run(Nt.Test.small{}, Val.word(v, a), y) == Some{Is.small(v)} : Maybe<&2, Bool>}:
  match v:
    case Fl.Val.lab{+k}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{+q, +x, +z}:
      {==}
    case Fl.Val.ctor{+k, +vs}:
      test.small.ctor(Fl.Val.length(vs), k, Fl.Val.is_data(Fl.Val.ctor{k, vs}), Re.Val.tree(vs, True{}), a, y)
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(+n)}:
      {==}
    case Fl.Val.u32{U32{+u}}:
      {==}
    case Fl.Val.word{0n, +w}:
      {==}
    case Fl.Val.word{1n+(+n), WCon{+b, +t}}:
      {==}
    case Fl.Val.odd{+k}:
      K.ff({Nt.Test.run(Nt.Test.small{}, Val.word(Fl.Val.odd{k}, a), y) == Some{Is.small(Fl.Val.odd{k})} : Maybe<&2, Bool>}, term)
    case Fl.Val.fun{+f, +vs}:
      test.small.fun(Fl.Val.length(vs), f, Re.Val.tree(vs, True{}), a, y)
    case Fl.Val.exp{+f, +vs}:
      test.small.exp(Fl.Val.length(vs), f, Re.Val.tree(vs, True{}), a, y)
    case Fl.Val.nil{}:
      K.ff({Nt.Test.run(Nt.Test.small{}, Val.word(Fl.Val.nil{}, a), y) == Some{Is.small(Fl.Val.nil{})} : Maybe<&2, Bool>}, term)
    case Fl.Val.con{+x, +z}:
      K.ff({Nt.Test.run(Nt.Test.small{}, Val.word(Fl.Val.con{x, z}, a), y) == Some{Is.small(Fl.Val.con{x, z})} : Maybe<&2, Bool>}, term)

def test.pair.ctor(n: Nat, +k: List<&2, Word(8n)>, +d: Bool, +xs: Gc.Tree, +a: Ad, +y: Nt.Wd) -> {Nt.Test.run(Nt.Test.is_pair{}, Tree.word(Re.Ctor.tree(n, k, d, xs), a), y) == Some{False{}} : Maybe<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      either(w => {Nt.Test.run(Nt.Test.is_pair{}, w, y) == Some{False{}} : Maybe<&2, Bool>}, Sl.Tree.if(d, Sl.Tree.of(k, 1n+p)), a, Nt.Wd.ptr{Nt.Cell.ctor{k, 1n+p}, d, Ad.a(a), Ad.u(a)}, {==}, +b => +s => +j => +u0 => {==})

def test.pair.fun(n: Nat, +f: Nt.Fn, +xs: Gc.Tree, +a: Ad, +y: Nt.Wd) -> {Nt.Test.run(Nt.Test.is_pair{}, Tree.word(Re.Held.tree(n, Nt.Wd.fun{f}, Nt.Cell.fun{}, f, xs), a), y) == Some{False{}} : Maybe<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def test.pair.exp(n: Nat, +f: Nt.Fn, +xs: Gc.Tree, +a: Ad, +y: Nt.Wd) -> {Nt.Test.run(Nt.Test.is_pair{}, Tree.word(Re.Held.tree(n, Nt.Wd.exp{f}, Nt.Cell.exp{}, f, xs), a), y) == Some{False{}} : Maybe<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def test.pair(v: Fl.Val, +a: Ad, +y: Nt.Wd, term: Ss.T(Fl.Val.is_term(v))) -> {Nt.Test.run(Nt.Test.is_pair{}, Val.word(v, a), y) == Some{Ss.Is.pair(v)} : Maybe<&2, Bool>}:
  match v:
    case Fl.Val.lab{+k}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{+q, +x, +z}:
      {==}
    case Fl.Val.ctor{+k, +vs}:
      test.pair.ctor(Fl.Val.length(vs), k, Fl.Val.is_data(Fl.Val.ctor{k, vs}), Re.Val.tree(vs, True{}), a, y)
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(+n)}:
      {==}
    case Fl.Val.u32{U32{+u}}:
      {==}
    case Fl.Val.word{0n, +w}:
      {==}
    case Fl.Val.word{1n+(+n), WCon{+b, +t}}:
      {==}
    case Fl.Val.odd{+k}:
      K.ff({Nt.Test.run(Nt.Test.is_pair{}, Val.word(Fl.Val.odd{k}, a), y) == Some{Ss.Is.pair(Fl.Val.odd{k})} : Maybe<&2, Bool>}, term)
    case Fl.Val.fun{+f, +vs}:
      test.pair.fun(Fl.Val.length(vs), f, Re.Val.tree(vs, True{}), a, y)
    case Fl.Val.exp{+f, +vs}:
      test.pair.exp(Fl.Val.length(vs), f, Re.Val.tree(vs, True{}), a, y)
    case Fl.Val.nil{}:
      K.ff({Nt.Test.run(Nt.Test.is_pair{}, Val.word(Fl.Val.nil{}, a), y) == Some{Ss.Is.pair(Fl.Val.nil{})} : Maybe<&2, Bool>}, term)
    case Fl.Val.con{+x, +z}:
      K.ff({Nt.Test.run(Nt.Test.is_pair{}, Val.word(Fl.Val.con{x, z}, a), y) == Some{Ss.Is.pair(Fl.Val.con{x, z})} : Maybe<&2, Bool>}, term)

def test.is_ctor.ctor(n: Nat, +k: List<&2, Word(8n)>, +d: Bool, +xs: Gc.Tree, +a: Ad, +y: Nt.Wd) -> {Nt.Test.run(Nt.Test.is_ctor{}, Tree.word(Re.Ctor.tree(n, k, d, xs), a), y) == Some{True{}} : Maybe<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      either(w => {Nt.Test.run(Nt.Test.is_ctor{}, w, y) == Some{True{}} : Maybe<&2, Bool>}, Sl.Tree.if(d, Sl.Tree.of(k, 1n+p)), a, Nt.Wd.ptr{Nt.Cell.ctor{k, 1n+p}, d, Ad.a(a), Ad.u(a)}, {==}, +b => +s => +j => +u0 => {==})

def test.is_ctor.fun(n: Nat, +f: Nt.Fn, +xs: Gc.Tree, +a: Ad, +y: Nt.Wd) -> {Nt.Test.run(Nt.Test.is_ctor{}, Tree.word(Re.Held.tree(n, Nt.Wd.fun{f}, Nt.Cell.fun{}, f, xs), a), y) == Some{False{}} : Maybe<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def test.is_ctor.exp(n: Nat, +f: Nt.Fn, +xs: Gc.Tree, +a: Ad, +y: Nt.Wd) -> {Nt.Test.run(Nt.Test.is_ctor{}, Tree.word(Re.Held.tree(n, Nt.Wd.exp{f}, Nt.Cell.exp{}, f, xs), a), y) == Some{False{}} : Maybe<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def test.is_ctor(v: Fl.Val, +a: Ad, +y: Nt.Wd, term: Ss.T(Fl.Val.is_term(v))) -> {Nt.Test.run(Nt.Test.is_ctor{}, Val.word(v, a), y) == Some{Is.ctor(v)} : Maybe<&2, Bool>}:
  match v:
    case Fl.Val.lab{+k}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{+q, +x, +z}:
      {==}
    case Fl.Val.ctor{+k, +vs}:
      test.is_ctor.ctor(Fl.Val.length(vs), k, Fl.Val.is_data(Fl.Val.ctor{k, vs}), Re.Val.tree(vs, True{}), a, y)
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(+n)}:
      {==}
    case Fl.Val.u32{U32{+u}}:
      {==}
    case Fl.Val.word{0n, +w}:
      {==}
    case Fl.Val.word{1n+(+n), WCon{+b, +t}}:
      {==}
    case Fl.Val.odd{+k}:
      K.ff({Nt.Test.run(Nt.Test.is_ctor{}, Val.word(Fl.Val.odd{k}, a), y) == Some{Is.ctor(Fl.Val.odd{k})} : Maybe<&2, Bool>}, term)
    case Fl.Val.fun{+f, +vs}:
      test.is_ctor.fun(Fl.Val.length(vs), f, Re.Val.tree(vs, True{}), a, y)
    case Fl.Val.exp{+f, +vs}:
      test.is_ctor.exp(Fl.Val.length(vs), f, Re.Val.tree(vs, True{}), a, y)
    case Fl.Val.nil{}:
      K.ff({Nt.Test.run(Nt.Test.is_ctor{}, Val.word(Fl.Val.nil{}, a), y) == Some{Is.ctor(Fl.Val.nil{})} : Maybe<&2, Bool>}, term)
    case Fl.Val.con{+x, +z}:
      K.ff({Nt.Test.run(Nt.Test.is_ctor{}, Val.word(Fl.Val.con{x, z}, a), y) == Some{Is.ctor(Fl.Val.con{x, z})} : Maybe<&2, Bool>}, term)

def test.num.ctor(n: Nat, +t0: Nt.Num, +k: List<&2, Word(8n)>, +d: Bool, +xs: Gc.Tree, +a: Ad, +y: Nt.Wd) -> {Nt.Test.run(Nt.Test.num{t0}, Tree.word(Re.Ctor.tree(n, k, d, xs), a), y) == Some{False{}} : Maybe<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      either(w => {Nt.Test.run(Nt.Test.num{t0}, w, y) == Some{False{}} : Maybe<&2, Bool>}, Sl.Tree.if(d, Sl.Tree.of(k, 1n+p)), a, Nt.Wd.ptr{Nt.Cell.ctor{k, 1n+p}, d, Ad.a(a), Ad.u(a)}, {==}, +b => +s => +j => +u0 => {==})

def test.num.fun(n: Nat, +t0: Nt.Num, +f: Nt.Fn, +xs: Gc.Tree, +a: Ad, +y: Nt.Wd) -> {Nt.Test.run(Nt.Test.num{t0}, Tree.word(Re.Held.tree(n, Nt.Wd.fun{f}, Nt.Cell.fun{}, f, xs), a), y) == Some{False{}} : Maybe<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def test.num.exp(n: Nat, +t0: Nt.Num, +f: Nt.Fn, +xs: Gc.Tree, +a: Ad, +y: Nt.Wd) -> {Nt.Test.run(Nt.Test.num{t0}, Tree.word(Re.Held.tree(n, Nt.Wd.exp{f}, Nt.Cell.exp{}, f, xs), a), y) == Some{False{}} : Maybe<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def test.num(v: Fl.Val, +t0: Nt.Num, +a: Ad, +y: Nt.Wd, term: Ss.T(Fl.Val.is_term(v))) -> {Nt.Test.run(Nt.Test.num{t0}, Val.word(v, a), y) == Some{Fl.Val.is_num(t0, v)} : Maybe<&2, Bool>}:
  match v:
    case Fl.Val.lab{+k}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{+q, +x, +z}:
      {==}
    case Fl.Val.ctor{+k, +vs}:
      test.num.ctor(Fl.Val.length(vs), t0, k, Fl.Val.is_data(Fl.Val.ctor{k, vs}), Re.Val.tree(vs, True{}), a, y)
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(+n)}:
      {==}
    case Fl.Val.u32{U32{+u}}:
      {==}
    case Fl.Val.word{0n, +w}:
      {==}
    case Fl.Val.word{1n+(+n), WCon{+b, +t}}:
      {==}
    case Fl.Val.odd{+k}:
      K.ff({Nt.Test.run(Nt.Test.num{t0}, Val.word(Fl.Val.odd{k}, a), y) == Some{Fl.Val.is_num(t0, Fl.Val.odd{k})} : Maybe<&2, Bool>}, term)
    case Fl.Val.fun{+f, +vs}:
      test.num.fun(Fl.Val.length(vs), t0, f, Re.Val.tree(vs, True{}), a, y)
    case Fl.Val.exp{+f, +vs}:
      test.num.exp(Fl.Val.length(vs), t0, f, Re.Val.tree(vs, True{}), a, y)
    case Fl.Val.nil{}:
      K.ff({Nt.Test.run(Nt.Test.num{t0}, Val.word(Fl.Val.nil{}, a), y) == Some{Fl.Val.is_num(t0, Fl.Val.nil{})} : Maybe<&2, Bool>}, term)
    case Fl.Val.con{+x, +z}:
      K.ff({Nt.Test.run(Nt.Test.num{t0}, Val.word(Fl.Val.con{x, z}, a), y) == Some{Fl.Val.is_num(t0, Fl.Val.con{x, z})} : Maybe<&2, Bool>}, term)

def test.none.ctor(n: Nat, +k: List<&2, Word(8n)>, +d: Bool, +xs: Gc.Tree, +a: Ad, +y: Nt.Wd) -> {Nt.Test.run(Nt.Test.none{}, Tree.word(Re.Ctor.tree(n, k, d, xs), a), y) == Some{False{}} : Maybe<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      either(w => {Nt.Test.run(Nt.Test.none{}, w, y) == Some{False{}} : Maybe<&2, Bool>}, Sl.Tree.if(d, Sl.Tree.of(k, 1n+p)), a, Nt.Wd.ptr{Nt.Cell.ctor{k, 1n+p}, d, Ad.a(a), Ad.u(a)}, {==}, +b => +s => +j => +u0 => {==})

def test.none.fun(n: Nat, +f: Nt.Fn, +xs: Gc.Tree, +a: Ad, +y: Nt.Wd) -> {Nt.Test.run(Nt.Test.none{}, Tree.word(Re.Held.tree(n, Nt.Wd.fun{f}, Nt.Cell.fun{}, f, xs), a), y) == Some{False{}} : Maybe<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def test.none.exp(n: Nat, +f: Nt.Fn, +xs: Gc.Tree, +a: Ad, +y: Nt.Wd) -> {Nt.Test.run(Nt.Test.none{}, Tree.word(Re.Held.tree(n, Nt.Wd.exp{f}, Nt.Cell.exp{}, f, xs), a), y) == Some{False{}} : Maybe<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def test.none(v: Fl.Val, +a: Ad, +y: Nt.Wd, term: Ss.T(Fl.Val.is_term(v))) -> {Nt.Test.run(Nt.Test.none{}, Val.word(v, a), y) == Some{False{}} : Maybe<&2, Bool>}:
  match v:
    case Fl.Val.lab{+k}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{+q, +x, +z}:
      {==}
    case Fl.Val.ctor{+k, +vs}:
      test.none.ctor(Fl.Val.length(vs), k, Fl.Val.is_data(Fl.Val.ctor{k, vs}), Re.Val.tree(vs, True{}), a, y)
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(+n)}:
      {==}
    case Fl.Val.u32{U32{+u}}:
      {==}
    case Fl.Val.word{0n, +w}:
      {==}
    case Fl.Val.word{1n+(+n), WCon{+b, +t}}:
      {==}
    case Fl.Val.odd{+k}:
      K.ff({Nt.Test.run(Nt.Test.none{}, Val.word(Fl.Val.odd{k}, a), y) == Some{False{}} : Maybe<&2, Bool>}, term)
    case Fl.Val.fun{+f, +vs}:
      test.none.fun(Fl.Val.length(vs), f, Re.Val.tree(vs, True{}), a, y)
    case Fl.Val.exp{+f, +vs}:
      test.none.exp(Fl.Val.length(vs), f, Re.Val.tree(vs, True{}), a, y)
    case Fl.Val.nil{}:
      K.ff({Nt.Test.run(Nt.Test.none{}, Val.word(Fl.Val.nil{}, a), y) == Some{False{}} : Maybe<&2, Bool>}, term)
    case Fl.Val.con{+x, +z}:
      K.ff({Nt.Test.run(Nt.Test.none{}, Val.word(Fl.Val.con{x, z}, a), y) == Some{False{}} : Maybe<&2, Bool>}, term)

def test.nil.ctor(n: Nat, +k: List<&2, Word(8n)>, +d: Bool, +xs: Gc.Tree, +a: Ad, +y: Nt.Wd) -> {Nt.Test.run(Nt.Test.nil{}, Tree.word(Re.Ctor.tree(n, k, d, xs), a), y) == Some{False{}} : Maybe<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      either(w => {Nt.Test.run(Nt.Test.nil{}, w, y) == Some{False{}} : Maybe<&2, Bool>}, Sl.Tree.if(d, Sl.Tree.of(k, 1n+p)), a, Nt.Wd.ptr{Nt.Cell.ctor{k, 1n+p}, d, Ad.a(a), Ad.u(a)}, {==}, +b => +s => +j => +u0 => {==})

def test.nil.fun(n: Nat, +f: Nt.Fn, +xs: Gc.Tree, +a: Ad, +y: Nt.Wd) -> {Nt.Test.run(Nt.Test.nil{}, Tree.word(Re.Held.tree(n, Nt.Wd.fun{f}, Nt.Cell.fun{}, f, xs), a), y) == Some{False{}} : Maybe<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def test.nil.exp(n: Nat, +f: Nt.Fn, +xs: Gc.Tree, +a: Ad, +y: Nt.Wd) -> {Nt.Test.run(Nt.Test.nil{}, Tree.word(Re.Held.tree(n, Nt.Wd.exp{f}, Nt.Cell.exp{}, f, xs), a), y) == Some{False{}} : Maybe<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def test.nil(v: Fl.Val, +a: Ad, +y: Nt.Wd, term: Ss.T(Fl.Val.is_term(v))) -> {Nt.Test.run(Nt.Test.nil{}, Val.word(v, a), y) == Some{False{}} : Maybe<&2, Bool>}:
  match v:
    case Fl.Val.lab{+k}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{+q, +x, +z}:
      {==}
    case Fl.Val.ctor{+k, +vs}:
      test.nil.ctor(Fl.Val.length(vs), k, Fl.Val.is_data(Fl.Val.ctor{k, vs}), Re.Val.tree(vs, True{}), a, y)
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(+n)}:
      {==}
    case Fl.Val.u32{U32{+u}}:
      {==}
    case Fl.Val.word{0n, +w}:
      {==}
    case Fl.Val.word{1n+(+n), WCon{+b, +t}}:
      {==}
    case Fl.Val.odd{+k}:
      K.ff({Nt.Test.run(Nt.Test.nil{}, Val.word(Fl.Val.odd{k}, a), y) == Some{False{}} : Maybe<&2, Bool>}, term)
    case Fl.Val.fun{+f, +vs}:
      test.nil.fun(Fl.Val.length(vs), f, Re.Val.tree(vs, True{}), a, y)
    case Fl.Val.exp{+f, +vs}:
      test.nil.exp(Fl.Val.length(vs), f, Re.Val.tree(vs, True{}), a, y)
    case Fl.Val.nil{}:
      K.ff({Nt.Test.run(Nt.Test.nil{}, Val.word(Fl.Val.nil{}, a), y) == Some{False{}} : Maybe<&2, Bool>}, term)
    case Fl.Val.con{+x, +z}:
      K.ff({Nt.Test.run(Nt.Test.nil{}, Val.word(Fl.Val.con{x, z}, a), y) == Some{False{}} : Maybe<&2, Bool>}, term)

def test.con.ctor(n: Nat, +k: List<&2, Word(8n)>, +d: Bool, +xs: Gc.Tree, +a: Ad, +y: Nt.Wd) -> {Nt.Test.run(Nt.Test.con{}, Tree.word(Re.Ctor.tree(n, k, d, xs), a), y) == Some{False{}} : Maybe<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      either(w => {Nt.Test.run(Nt.Test.con{}, w, y) == Some{False{}} : Maybe<&2, Bool>}, Sl.Tree.if(d, Sl.Tree.of(k, 1n+p)), a, Nt.Wd.ptr{Nt.Cell.ctor{k, 1n+p}, d, Ad.a(a), Ad.u(a)}, {==}, +b => +s => +j => +u0 => {==})

def test.con.fun(n: Nat, +f: Nt.Fn, +xs: Gc.Tree, +a: Ad, +y: Nt.Wd) -> {Nt.Test.run(Nt.Test.con{}, Tree.word(Re.Held.tree(n, Nt.Wd.fun{f}, Nt.Cell.fun{}, f, xs), a), y) == Some{False{}} : Maybe<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def test.con.exp(n: Nat, +f: Nt.Fn, +xs: Gc.Tree, +a: Ad, +y: Nt.Wd) -> {Nt.Test.run(Nt.Test.con{}, Tree.word(Re.Held.tree(n, Nt.Wd.exp{f}, Nt.Cell.exp{}, f, xs), a), y) == Some{False{}} : Maybe<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def test.con(v: Fl.Val, +a: Ad, +y: Nt.Wd, term: Ss.T(Fl.Val.is_term(v))) -> {Nt.Test.run(Nt.Test.con{}, Val.word(v, a), y) == Some{False{}} : Maybe<&2, Bool>}:
  match v:
    case Fl.Val.lab{+k}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{+q, +x, +z}:
      {==}
    case Fl.Val.ctor{+k, +vs}:
      test.con.ctor(Fl.Val.length(vs), k, Fl.Val.is_data(Fl.Val.ctor{k, vs}), Re.Val.tree(vs, True{}), a, y)
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(+n)}:
      {==}
    case Fl.Val.u32{U32{+u}}:
      {==}
    case Fl.Val.word{0n, +w}:
      {==}
    case Fl.Val.word{1n+(+n), WCon{+b, +t}}:
      {==}
    case Fl.Val.odd{+k}:
      K.ff({Nt.Test.run(Nt.Test.con{}, Val.word(Fl.Val.odd{k}, a), y) == Some{False{}} : Maybe<&2, Bool>}, term)
    case Fl.Val.fun{+f, +vs}:
      test.con.fun(Fl.Val.length(vs), f, Re.Val.tree(vs, True{}), a, y)
    case Fl.Val.exp{+f, +vs}:
      test.con.exp(Fl.Val.length(vs), f, Re.Val.tree(vs, True{}), a, y)
    case Fl.Val.nil{}:
      K.ff({Nt.Test.run(Nt.Test.con{}, Val.word(Fl.Val.nil{}, a), y) == Some{False{}} : Maybe<&2, Bool>}, term)
    case Fl.Val.con{+x, +z}:
      K.ff({Nt.Test.run(Nt.Test.con{}, Val.word(Fl.Val.con{x, z}, a), y) == Some{False{}} : Maybe<&2, Bool>}, term)

# Numbers and constructors
# ------------------------

# the name of a constructor, and how many fields it has
def View.label(c: Maybe<&2, Fl.View>) -> Maybe<&2, List<&2, Word(8n)>>:
  match c:
    case Some{Fl.View{k, _}}:
      Some{k}
    case None{}:
      None{}

def View.count(c: Maybe<&2, Fl.View>) -> Nat:
  match c:
    case Some{Fl.View{_, vs}}:
      Fl.Val.length(vs)
    case None{}:
      0n

def word.number.ctor(n: Nat, +k: List<&2, Word(8n)>, +d: Bool, +xs: Gc.Tree, +a: Ad) -> {Nt.Wd.number(Tree.word(Re.Ctor.tree(n, k, d, xs), a)) == None{} : Maybe<&2, Nt.Number>}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      either(w => {Nt.Wd.number(w) == None{} : Maybe<&2, Nt.Number>}, Sl.Tree.if(d, Sl.Tree.of(k, 1n+p)), a, Nt.Wd.ptr{Nt.Cell.ctor{k, 1n+p}, d, Ad.a(a), Ad.u(a)}, {==}, +b => +s => +j => +u0 => {==})

def word.number.fun(n: Nat, +f: Nt.Fn, +xs: Gc.Tree, +a: Ad) -> {Nt.Wd.number(Tree.word(Re.Held.tree(n, Nt.Wd.fun{f}, Nt.Cell.fun{}, f, xs), a)) == None{} : Maybe<&2, Nt.Number>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def word.number.exp(n: Nat, +f: Nt.Fn, +xs: Gc.Tree, +a: Ad) -> {Nt.Wd.number(Tree.word(Re.Held.tree(n, Nt.Wd.exp{f}, Nt.Cell.exp{}, f, xs), a)) == None{} : Maybe<&2, Nt.Number>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def word.number(v: Fl.Val, +a: Ad, term: Ss.T(Fl.Val.is_term(v))) -> {Nt.Wd.number(Val.word(v, a)) == Fl.Val.number(v) : Maybe<&2, Nt.Number>}:
  match v:
    case Fl.Val.lab{+k}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{+q, +x, +z}:
      {==}
    case Fl.Val.ctor{+k, +vs}:
      word.number.ctor(Fl.Val.length(vs), k, Fl.Val.is_data(Fl.Val.ctor{k, vs}), Re.Val.tree(vs, True{}), a)
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(+n)}:
      {==}
    case Fl.Val.u32{U32{+u}}:
      {==}
    case Fl.Val.word{0n, +w}:
      {==}
    case Fl.Val.word{1n+(+n), WCon{+b, +t}}:
      {==}
    case Fl.Val.odd{+k}:
      K.ff({Nt.Wd.number(Val.word(Fl.Val.odd{k}, a)) == Fl.Val.number(Fl.Val.odd{k}) : Maybe<&2, Nt.Number>}, term)
    case Fl.Val.fun{+f, +vs}:
      word.number.fun(Fl.Val.length(vs), f, Re.Val.tree(vs, True{}), a)
    case Fl.Val.exp{+f, +vs}:
      word.number.exp(Fl.Val.length(vs), f, Re.Val.tree(vs, True{}), a)
    case Fl.Val.nil{}:
      K.ff({Nt.Wd.number(Val.word(Fl.Val.nil{}, a)) == Fl.Val.number(Fl.Val.nil{}) : Maybe<&2, Nt.Number>}, term)
    case Fl.Val.con{+x, +z}:
      K.ff({Nt.Wd.number(Val.word(Fl.Val.con{x, z}, a)) == Fl.Val.number(Fl.Val.con{x, z}) : Maybe<&2, Nt.Number>}, term)

def word.label.ctor(n: Nat, +k: List<&2, Word(8n)>, +d: Bool, +xs: Gc.Tree, +a: Nat, +uc: Bool) -> {Nt.Wd.label(Tree.cell(Re.Ctor.tree(n, k, d, xs), a, uc)) == Some{k} : Maybe<&2, List<&2, Word(8n)>>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def word.label.fun(n: Nat, +f: Nt.Fn, +xs: Gc.Tree, +a: Nat, +uc: Bool) -> {Nt.Wd.label(Tree.cell(Re.Held.tree(n, Nt.Wd.fun{f}, Nt.Cell.fun{}, f, xs), a, uc)) == None{} : Maybe<&2, List<&2, Word(8n)>>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def word.label.exp(n: Nat, +f: Nt.Fn, +xs: Gc.Tree, +a: Nat, +uc: Bool) -> {Nt.Wd.label(Tree.cell(Re.Held.tree(n, Nt.Wd.exp{f}, Nt.Cell.exp{}, f, xs), a, uc)) == None{} : Maybe<&2, List<&2, Word(8n)>>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def word.label(v: Fl.Val, +a: Nat, +uc: Bool, term: Ss.T(Fl.Val.is_term(v))) -> {Nt.Wd.label(Val.cell(v, a, uc)) == View.label(Fl.Val.view(v)) : Maybe<&2, List<&2, Word(8n)>>}:
  match v:
    case Fl.Val.lab{+k}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{+q, +x, +z}:
      {==}
    case Fl.Val.ctor{+k, +vs}:
      word.label.ctor(Fl.Val.length(vs), k, Fl.Val.is_data(Fl.Val.ctor{k, vs}), Re.Val.tree(vs, True{}), a, uc)
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(+n)}:
      {==}
    case Fl.Val.u32{U32{+u}}:
      {==}
    case Fl.Val.word{0n, +w}:
      {==}
    case Fl.Val.word{1n+(+n), WCon{+b, +t}}:
      {==}
    case Fl.Val.odd{+k}:
      K.ff({Nt.Wd.label(Val.cell(Fl.Val.odd{k}, a, uc)) == View.label(Fl.Val.view(Fl.Val.odd{k})) : Maybe<&2, List<&2, Word(8n)>>}, term)
    case Fl.Val.fun{+f, +vs}:
      word.label.fun(Fl.Val.length(vs), f, Re.Val.tree(vs, True{}), a, uc)
    case Fl.Val.exp{+f, +vs}:
      word.label.exp(Fl.Val.length(vs), f, Re.Val.tree(vs, True{}), a, uc)
    case Fl.Val.nil{}:
      K.ff({Nt.Wd.label(Val.cell(Fl.Val.nil{}, a, uc)) == View.label(Fl.Val.view(Fl.Val.nil{})) : Maybe<&2, List<&2, Word(8n)>>}, term)
    case Fl.Val.con{+x, +z}:
      K.ff({Nt.Wd.label(Val.cell(Fl.Val.con{x, z}, a, uc)) == View.label(Fl.Val.view(Fl.Val.con{x, z})) : Maybe<&2, List<&2, Word(8n)>>}, term)

def word.count.ctor(n: Nat, +k: List<&2, Word(8n)>, +d: Bool, +xs: Gc.Tree, +a: Nat, +uc: Bool) -> {Nt.Wd.count(Tree.cell(Re.Ctor.tree(n, k, d, xs), a, uc)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def word.count.fun(n: Nat, +f: Nt.Fn, +xs: Gc.Tree, +a: Nat, +uc: Bool) -> {Nt.Wd.count(Tree.cell(Re.Held.tree(n, Nt.Wd.fun{f}, Nt.Cell.fun{}, f, xs), a, uc)) == 0n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def word.count.exp(n: Nat, +f: Nt.Fn, +xs: Gc.Tree, +a: Nat, +uc: Bool) -> {Nt.Wd.count(Tree.cell(Re.Held.tree(n, Nt.Wd.exp{f}, Nt.Cell.exp{}, f, xs), a, uc)) == 0n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def word.count(v: Fl.Val, +a: Nat, +uc: Bool, term: Ss.T(Fl.Val.is_term(v))) -> {Nt.Wd.count(Val.cell(v, a, uc)) == View.count(Fl.Val.view(v)) : Nat}:
  match v:
    case Fl.Val.lab{+k}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{+q, +x, +z}:
      {==}
    case Fl.Val.ctor{+k, +vs}:
      word.count.ctor(Fl.Val.length(vs), k, Fl.Val.is_data(Fl.Val.ctor{k, vs}), Re.Val.tree(vs, True{}), a, uc)
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(+n)}:
      {==}
    case Fl.Val.u32{U32{+u}}:
      {==}
    case Fl.Val.word{0n, +w}:
      {==}
    case Fl.Val.word{1n+(+n), WCon{+b, +t}}:
      {==}
    case Fl.Val.odd{+k}:
      K.ff({Nt.Wd.count(Val.cell(Fl.Val.odd{k}, a, uc)) == View.count(Fl.Val.view(Fl.Val.odd{k})) : Nat}, term)
    case Fl.Val.fun{+f, +vs}:
      word.count.fun(Fl.Val.length(vs), f, Re.Val.tree(vs, True{}), a, uc)
    case Fl.Val.exp{+f, +vs}:
      word.count.exp(Fl.Val.length(vs), f, Re.Val.tree(vs, True{}), a, uc)
    case Fl.Val.nil{}:
      K.ff({Nt.Wd.count(Val.cell(Fl.Val.nil{}, a, uc)) == View.count(Fl.Val.view(Fl.Val.nil{})) : Nat}, term)
    case Fl.Val.con{+x, +z}:
      K.ff({Nt.Wd.count(Val.cell(Fl.Val.con{x, z}, a, uc)) == View.count(Fl.Val.view(Fl.Val.con{x, z})) : Nat}, term)

# the bit that a constructor k of n fields is
def Bit.of(n: Nat, k: List<&2, Word(8n)>) -> Maybe<&2, Bool>:
  match n:
    case 0n:
      Pg.Program.unbit(k)
    case 1n+_:
      None{}

def Val.bit(v: Fl.Val) -> Maybe<&2, Bool>:
  match v:
    case Fl.Val.ctor{k, vs}:
      Bit.of(Fl.Val.length(vs), k)
    case _:
      None{}

def word.sort.ctor(n: Nat, +k: List<&2, Word(8n)>, +d: Bool, +xs: Gc.Tree, +a: Ad) -> {Nt.Wd.sort(Tree.word(Re.Ctor.tree(n, k, d, xs), a)) == Nt.Sort.value{} : Nt.Sort}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      either(w => {Nt.Wd.sort(w) == Nt.Sort.value{} : Nt.Sort}, Sl.Tree.if(d, Sl.Tree.of(k, 1n+p)), a, Nt.Wd.ptr{Nt.Cell.ctor{k, 1n+p}, d, Ad.a(a), Ad.u(a)}, {==}, +b => +s => +j => +u0 => {==})

def word.sort.fun(n: Nat, +f: Nt.Fn, +xs: Gc.Tree, +a: Ad) -> {Nt.Wd.sort(Tree.word(Re.Held.tree(n, Nt.Wd.fun{f}, Nt.Cell.fun{}, f, xs), a)) == Nt.Sort.value{} : Nt.Sort}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def word.sort.exp(n: Nat, +f: Nt.Fn, +xs: Gc.Tree, +a: Ad) -> {Nt.Wd.sort(Tree.word(Re.Held.tree(n, Nt.Wd.exp{f}, Nt.Cell.exp{}, f, xs), a)) == Nt.Sort.value{} : Nt.Sort}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def word.sort(v: Fl.Val, +a: Ad, term: Ss.T(Fl.Val.is_term(v))) -> {Nt.Wd.sort(Val.word(v, a)) == Nt.Sort.value{} : Nt.Sort}:
  match v:
    case Fl.Val.lab{+k}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{+q, +x, +z}:
      {==}
    case Fl.Val.ctor{+k, +vs}:
      word.sort.ctor(Fl.Val.length(vs), k, Fl.Val.is_data(Fl.Val.ctor{k, vs}), Re.Val.tree(vs, True{}), a)
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(+n)}:
      {==}
    case Fl.Val.u32{U32{+u}}:
      {==}
    case Fl.Val.word{0n, +w}:
      {==}
    case Fl.Val.word{1n+(+n), WCon{+b, +t}}:
      {==}
    case Fl.Val.odd{+k}:
      K.ff({Nt.Wd.sort(Val.word(Fl.Val.odd{k}, a)) == Nt.Sort.value{} : Nt.Sort}, term)
    case Fl.Val.fun{+f, +vs}:
      word.sort.fun(Fl.Val.length(vs), f, Re.Val.tree(vs, True{}), a)
    case Fl.Val.exp{+f, +vs}:
      word.sort.exp(Fl.Val.length(vs), f, Re.Val.tree(vs, True{}), a)
    case Fl.Val.nil{}:
      K.ff({Nt.Wd.sort(Val.word(Fl.Val.nil{}, a)) == Nt.Sort.value{} : Nt.Sort}, term)
    case Fl.Val.con{+x, +z}:
      K.ff({Nt.Wd.sort(Val.word(Fl.Val.con{x, z}, a)) == Nt.Sort.value{} : Nt.Sort}, term)

def word.bit.ctor(n: Nat, +k: List<&2, Word(8n)>, +d: Bool, +xs: Gc.Tree, +a: Ad) -> {Nt.Wd.bit(Tree.word(Re.Ctor.tree(n, k, d, xs), a)) == Bit.of(n, k) : Maybe<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      either(w => {Nt.Wd.bit(w) == Bit.of((1n+p), k) : Maybe<&2, Bool>}, Sl.Tree.if(d, Sl.Tree.of(k, 1n+p)), a, Nt.Wd.ptr{Nt.Cell.ctor{k, 1n+p}, d, Ad.a(a), Ad.u(a)}, {==}, +b => +s => +j => +u0 => {==})

def word.bit.fun(n: Nat, +f: Nt.Fn, +xs: Gc.Tree, +a: Ad) -> {Nt.Wd.bit(Tree.word(Re.Held.tree(n, Nt.Wd.fun{f}, Nt.Cell.fun{}, f, xs), a)) == None{} : Maybe<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def word.bit.exp(n: Nat, +f: Nt.Fn, +xs: Gc.Tree, +a: Ad) -> {Nt.Wd.bit(Tree.word(Re.Held.tree(n, Nt.Wd.exp{f}, Nt.Cell.exp{}, f, xs), a)) == None{} : Maybe<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def word.bit(v: Fl.Val, +a: Ad, term: Ss.T(Fl.Val.is_term(v))) -> {Nt.Wd.bit(Val.word(v, a)) == Val.bit(v) : Maybe<&2, Bool>}:
  match v:
    case Fl.Val.lab{+k}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{+q, +x, +z}:
      {==}
    case Fl.Val.ctor{+k, +vs}:
      word.bit.ctor(Fl.Val.length(vs), k, Fl.Val.is_data(Fl.Val.ctor{k, vs}), Re.Val.tree(vs, True{}), a)
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(+n)}:
      {==}
    case Fl.Val.u32{U32{+u}}:
      {==}
    case Fl.Val.word{0n, +w}:
      {==}
    case Fl.Val.word{1n+(+n), WCon{+b, +t}}:
      {==}
    case Fl.Val.odd{+k}:
      K.ff({Nt.Wd.bit(Val.word(Fl.Val.odd{k}, a)) == Val.bit(Fl.Val.odd{k}) : Maybe<&2, Bool>}, term)
    case Fl.Val.fun{+f, +vs}:
      word.bit.fun(Fl.Val.length(vs), f, Re.Val.tree(vs, True{}), a)
    case Fl.Val.exp{+f, +vs}:
      word.bit.exp(Fl.Val.length(vs), f, Re.Val.tree(vs, True{}), a)
    case Fl.Val.nil{}:
      K.ff({Nt.Wd.bit(Val.word(Fl.Val.nil{}, a)) == Val.bit(Fl.Val.nil{}) : Maybe<&2, Bool>}, term)
    case Fl.Val.con{+x, +z}:
      K.ff({Nt.Wd.bit(Val.word(Fl.Val.con{x, z}, a)) == Val.bit(Fl.Val.con{x, z}) : Maybe<&2, Bool>}, term)

def test.ctor.ctor(n: Nat, +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +d: Bool, +xs: Gc.Tree, +a: Nat, +uc: Bool) -> {Nt.Test.run(Nt.Test.ctor{j}, Tree.cell(Re.Ctor.tree(n, k, d, xs), a, uc), Nt.Wd.none{}) == Some{Sd.Name.is_eq(k, j)} : Maybe<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def test.ctor.fun(n: Nat, +j: List<&2, Word(8n)>, +f: Nt.Fn, +xs: Gc.Tree, +a: Nat, +uc: Bool) -> {Nt.Test.run(Nt.Test.ctor{j}, Tree.cell(Re.Held.tree(n, Nt.Wd.fun{f}, Nt.Cell.fun{}, f, xs), a, uc), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def test.ctor.exp(n: Nat, +j: List<&2, Word(8n)>, +f: Nt.Fn, +xs: Gc.Tree, +a: Nat, +uc: Bool) -> {Nt.Test.run(Nt.Test.ctor{j}, Tree.cell(Re.Held.tree(n, Nt.Wd.exp{f}, Nt.Cell.exp{}, f, xs), a, uc), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def test.ctor(v: Fl.Val, +j: List<&2, Word(8n)>, +a: Nat, +uc: Bool, term: Ss.T(Fl.Val.is_term(v))) -> {Nt.Test.run(Nt.Test.ctor{j}, Val.cell(v, a, uc), Nt.Wd.none{}) == Some{Nt.Label.is(View.label(Fl.Val.view(v)), j)} : Maybe<&2, Bool>}:
  match v:
    case Fl.Val.lab{+k}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{+q, +x, +z}:
      {==}
    case Fl.Val.ctor{+k, +vs}:
      test.ctor.ctor(Fl.Val.length(vs), j, k, Fl.Val.is_data(Fl.Val.ctor{k, vs}), Re.Val.tree(vs, True{}), a, uc)
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(+n)}:
      {==}
    case Fl.Val.u32{U32{+u}}:
      {==}
    case Fl.Val.word{0n, +w}:
      {==}
    case Fl.Val.word{1n+(+n), WCon{+b, +t}}:
      {==}
    case Fl.Val.odd{+k}:
      K.ff({Nt.Test.run(Nt.Test.ctor{j}, Val.cell(Fl.Val.odd{k}, a, uc), Nt.Wd.none{}) == Some{Nt.Label.is(View.label(Fl.Val.view(Fl.Val.odd{k})), j)} : Maybe<&2, Bool>}, term)
    case Fl.Val.fun{+f, +vs}:
      test.ctor.fun(Fl.Val.length(vs), j, f, Re.Val.tree(vs, True{}), a, uc)
    case Fl.Val.exp{+f, +vs}:
      test.ctor.exp(Fl.Val.length(vs), j, f, Re.Val.tree(vs, True{}), a, uc)
    case Fl.Val.nil{}:
      K.ff({Nt.Test.run(Nt.Test.ctor{j}, Val.cell(Fl.Val.nil{}, a, uc), Nt.Wd.none{}) == Some{Nt.Label.is(View.label(Fl.Val.view(Fl.Val.nil{})), j)} : Maybe<&2, Bool>}, term)
    case Fl.Val.con{+x, +z}:
      K.ff({Nt.Test.run(Nt.Test.ctor{j}, Val.cell(Fl.Val.con{x, z}, a, uc), Nt.Wd.none{}) == Some{Nt.Label.is(View.label(Fl.Val.view(Fl.Val.con{x, z})), j)} : Maybe<&2, Bool>}, term)

def test.exact.ctor(n: Nat, +j: List<&2, Word(8n)>, +m: Nat, +k: List<&2, Word(8n)>, +d: Bool, +xs: Gc.Tree, +a: Nat, +uc: Bool) -> {Nt.Test.run(Nt.Test.exact{j, m}, Tree.cell(Re.Ctor.tree(n, k, d, xs), a, uc), Nt.Wd.none{}) == Some{Bool.and(Sd.Name.is_eq(k, j), Nat.is_eq(m, n))} : Maybe<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def test.exact.fun(n: Nat, +j: List<&2, Word(8n)>, +m: Nat, +f: Nt.Fn, +xs: Gc.Tree, +a: Nat, +uc: Bool) -> {Nt.Test.run(Nt.Test.exact{j, m}, Tree.cell(Re.Held.tree(n, Nt.Wd.fun{f}, Nt.Cell.fun{}, f, xs), a, uc), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def test.exact.exp(n: Nat, +j: List<&2, Word(8n)>, +m: Nat, +f: Nt.Fn, +xs: Gc.Tree, +a: Nat, +uc: Bool) -> {Nt.Test.run(Nt.Test.exact{j, m}, Tree.cell(Re.Held.tree(n, Nt.Wd.exp{f}, Nt.Cell.exp{}, f, xs), a, uc), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def test.exact(v: Fl.Val, +j: List<&2, Word(8n)>, +m: Nat, +a: Nat, +uc: Bool, term: Ss.T(Fl.Val.is_term(v))) -> {Nt.Test.run(Nt.Test.exact{j, m}, Val.cell(v, a, uc), Nt.Wd.none{}) == Some{Bool.and(Nt.Label.is(View.label(Fl.Val.view(v)), j), Nat.is_eq(m, View.count(Fl.Val.view(v))))} : Maybe<&2, Bool>}:
  match v:
    case Fl.Val.lab{+k}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{+q, +x, +z}:
      {==}
    case Fl.Val.ctor{+k, +vs}:
      test.exact.ctor(Fl.Val.length(vs), j, m, k, Fl.Val.is_data(Fl.Val.ctor{k, vs}), Re.Val.tree(vs, True{}), a, uc)
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(+n)}:
      {==}
    case Fl.Val.u32{U32{+u}}:
      {==}
    case Fl.Val.word{0n, +w}:
      {==}
    case Fl.Val.word{1n+(+n), WCon{+b, +t}}:
      {==}
    case Fl.Val.odd{+k}:
      K.ff({Nt.Test.run(Nt.Test.exact{j, m}, Val.cell(Fl.Val.odd{k}, a, uc), Nt.Wd.none{}) == Some{Bool.and(Nt.Label.is(View.label(Fl.Val.view(Fl.Val.odd{k})), j), Nat.is_eq(m, View.count(Fl.Val.view(Fl.Val.odd{k}))))} : Maybe<&2, Bool>}, term)
    case Fl.Val.fun{+f, +vs}:
      test.exact.fun(Fl.Val.length(vs), j, m, f, Re.Val.tree(vs, True{}), a, uc)
    case Fl.Val.exp{+f, +vs}:
      test.exact.exp(Fl.Val.length(vs), j, m, f, Re.Val.tree(vs, True{}), a, uc)
    case Fl.Val.nil{}:
      K.ff({Nt.Test.run(Nt.Test.exact{j, m}, Val.cell(Fl.Val.nil{}, a, uc), Nt.Wd.none{}) == Some{Bool.and(Nt.Label.is(View.label(Fl.Val.view(Fl.Val.nil{})), j), Nat.is_eq(m, View.count(Fl.Val.view(Fl.Val.nil{}))))} : Maybe<&2, Bool>}, term)
    case Fl.Val.con{+x, +z}:
      K.ff({Nt.Test.run(Nt.Test.exact{j, m}, Val.cell(Fl.Val.con{x, z}, a, uc), Nt.Wd.none{}) == Some{Bool.and(Nt.Label.is(View.label(Fl.Val.view(Fl.Val.con{x, z})), j), Nat.is_eq(m, View.count(Fl.Val.view(Fl.Val.con{x, z}))))} : Maybe<&2, Bool>}, term)

def test.count.ctor(n: Nat, +j: List<&2, Word(8n)>, +m: Nat, +k: List<&2, Word(8n)>, +d: Bool, +xs: Gc.Tree, +a: Nat, +uc: Bool) -> {Nt.Test.run(Nt.Test.count{j, m}, Tree.cell(Re.Ctor.tree(n, k, d, xs), a, uc), Nt.Wd.none{}) == Nt.Test.count.if(Sd.Name.is_eq(k, j), m, n) : Maybe<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def test.count.fun(n: Nat, +j: List<&2, Word(8n)>, +m: Nat, +f: Nt.Fn, +xs: Gc.Tree, +a: Nat, +uc: Bool) -> {Nt.Test.run(Nt.Test.count{j, m}, Tree.cell(Re.Held.tree(n, Nt.Wd.fun{f}, Nt.Cell.fun{}, f, xs), a, uc), Nt.Wd.none{}) == None{} : Maybe<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def test.count.exp(n: Nat, +j: List<&2, Word(8n)>, +m: Nat, +f: Nt.Fn, +xs: Gc.Tree, +a: Nat, +uc: Bool) -> {Nt.Test.run(Nt.Test.count{j, m}, Tree.cell(Re.Held.tree(n, Nt.Wd.exp{f}, Nt.Cell.exp{}, f, xs), a, uc), Nt.Wd.none{}) == None{} : Maybe<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def test.count(v: Fl.Val, +j: List<&2, Word(8n)>, +m: Nat, +a: Nat, +uc: Bool, term: Ss.T(Fl.Val.is_term(v))) -> {Nt.Test.run(Nt.Test.count{j, m}, Val.cell(v, a, uc), Nt.Wd.none{}) == Nt.Test.count.if(Nt.Label.is(View.label(Fl.Val.view(v)), j), m, View.count(Fl.Val.view(v))) : Maybe<&2, Bool>}:
  match v:
    case Fl.Val.lab{+k}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{+q, +x, +z}:
      {==}
    case Fl.Val.ctor{+k, +vs}:
      test.count.ctor(Fl.Val.length(vs), j, m, k, Fl.Val.is_data(Fl.Val.ctor{k, vs}), Re.Val.tree(vs, True{}), a, uc)
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(+n)}:
      {==}
    case Fl.Val.u32{U32{+u}}:
      {==}
    case Fl.Val.word{0n, +w}:
      {==}
    case Fl.Val.word{1n+(+n), WCon{+b, +t}}:
      {==}
    case Fl.Val.odd{+k}:
      K.ff({Nt.Test.run(Nt.Test.count{j, m}, Val.cell(Fl.Val.odd{k}, a, uc), Nt.Wd.none{}) == Nt.Test.count.if(Nt.Label.is(View.label(Fl.Val.view(Fl.Val.odd{k})), j), m, View.count(Fl.Val.view(Fl.Val.odd{k}))) : Maybe<&2, Bool>}, term)
    case Fl.Val.fun{+f, +vs}:
      test.count.fun(Fl.Val.length(vs), j, m, f, Re.Val.tree(vs, True{}), a, uc)
    case Fl.Val.exp{+f, +vs}:
      test.count.exp(Fl.Val.length(vs), j, m, f, Re.Val.tree(vs, True{}), a, uc)
    case Fl.Val.nil{}:
      K.ff({Nt.Test.run(Nt.Test.count{j, m}, Val.cell(Fl.Val.nil{}, a, uc), Nt.Wd.none{}) == Nt.Test.count.if(Nt.Label.is(View.label(Fl.Val.view(Fl.Val.nil{})), j), m, View.count(Fl.Val.view(Fl.Val.nil{}))) : Maybe<&2, Bool>}, term)
    case Fl.Val.con{+x, +z}:
      K.ff({Nt.Test.run(Nt.Test.count{j, m}, Val.cell(Fl.Val.con{x, z}, a, uc), Nt.Wd.none{}) == Nt.Test.count.if(Nt.Label.is(View.label(Fl.Val.view(Fl.Val.con{x, z})), j), m, View.count(Fl.Val.view(Fl.Val.con{x, z}))) : Maybe<&2, Bool>}, term)

# Data
# ----

def seen.data(d: Bool, t: Sl.Tree, +c: Nt.Cell, +p: Ad) -> {Nt.Wd.is_data(Ad.word(Sl.Tree.if(d, t), p, Nt.Wd.ptr{c, d, Ad.a(p), Ad.u(p)})) == d : Bool}:
  match d t p:
    case False{} _ _:
      {==}
    case True{} Sl.Tree.none{} _:
      {==}
    case True{} Sl.Tree.leaf{} Ad{_, _, _, True{}, _}:
      {==}
    case True{} Sl.Tree.node{} Ad{_, _, _, True{}, _}:
      {==}
    case True{} Sl.Tree.leaf{} Ad{_, _, _, False{}, _}:
      {==}
    case True{} Sl.Tree.node{} Ad{_, _, _, False{}, _}:
      {==}

# the word of a cell is Data when the cell is
def cell.data(t: Nt.Cell, +d: Bool, +p: Ad) -> {Nt.Wd.is_data(Cell.word(t, d, p)) == d : Bool}:
  match t:
    case Nt.Cell.ctor{+k, +n}:
      seen.data(d, Sl.Tree.of(k, n), Nt.Cell.ctor{k, n}, p)
    case Nt.Cell.pair{_}:
      {==}
    case Nt.Cell.con{}:
      {==}
    case Nt.Cell.fun{}:
      {==}
    case Nt.Cell.exp{}:
      {==}
    case Nt.Cell.frame{}:
      {==}

# the list of the fields of a constructor is a list
def fields.end(vs: Fl.Val, +k: List<&2, Word(8n)>, +a: Ad, good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{}))) ->
  {Nt.Wd.is_data(Tree.word(Re.Ctor.tree(Fl.Val.length(vs), k, Fl.Val.is_data(Fl.Val.ctor{k, vs}), Re.Val.tree(vs, True{})), a)) == Fl.Val.is_data(Fl.Val.ctor{k, vs}) : Bool}:
  match vs:
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+x, +z}:
      cell.data(Nt.Cell.ctor{k, Fl.Val.length(Fl.Val.con{x, z})}, Fl.Val.is_data(Fl.Val.ctor{k, Fl.Val.con{x, z}}), a)
    case Fl.Val.lab{+k}:
      K.ff({Nt.Wd.is_data(Tree.word(Re.Ctor.tree(Fl.Val.length(Fl.Val.lab{k}), k, Fl.Val.is_data(Fl.Val.ctor{k, Fl.Val.lab{k}}), Re.Val.tree(Fl.Val.lab{k}, True{})), a)) == Fl.Val.is_data(Fl.Val.ctor{k, Fl.Val.lab{k}}) : Bool}, good)
    case Fl.Val.rfl{}:
      K.ff({Nt.Wd.is_data(Tree.word(Re.Ctor.tree(Fl.Val.length(Fl.Val.rfl{}), k, Fl.Val.is_data(Fl.Val.ctor{k, Fl.Val.rfl{}}), Re.Val.tree(Fl.Val.rfl{}, True{})), a)) == Fl.Val.is_data(Fl.Val.ctor{k, Fl.Val.rfl{}}) : Bool}, good)
    case Fl.Val.opq{}:
      K.ff({Nt.Wd.is_data(Tree.word(Re.Ctor.tree(Fl.Val.length(Fl.Val.opq{}), k, Fl.Val.is_data(Fl.Val.ctor{k, Fl.Val.opq{}}), Re.Val.tree(Fl.Val.opq{}, True{})), a)) == Fl.Val.is_data(Fl.Val.ctor{k, Fl.Val.opq{}}) : Bool}, good)
    case Fl.Val.tup{+q, +x, +z}:
      K.ff({Nt.Wd.is_data(Tree.word(Re.Ctor.tree(Fl.Val.length(Fl.Val.tup{q, x, z}), k, Fl.Val.is_data(Fl.Val.ctor{k, Fl.Val.tup{q, x, z}}), Re.Val.tree(Fl.Val.tup{q, x, z}, True{})), a)) == Fl.Val.is_data(Fl.Val.ctor{k, Fl.Val.tup{q, x, z}}) : Bool}, good)
    case Fl.Val.ctor{+j, +us}:
      K.ff({Nt.Wd.is_data(Tree.word(Re.Ctor.tree(Fl.Val.length(Fl.Val.ctor{j, us}), k, Fl.Val.is_data(Fl.Val.ctor{k, Fl.Val.ctor{j, us}}), Re.Val.tree(Fl.Val.ctor{j, us}, True{})), a)) == Fl.Val.is_data(Fl.Val.ctor{k, Fl.Val.ctor{j, us}}) : Bool}, good)
    case Fl.Val.nat{+n}:
      K.ff({Nt.Wd.is_data(Tree.word(Re.Ctor.tree(Fl.Val.length(Fl.Val.nat{n}), k, Fl.Val.is_data(Fl.Val.ctor{k, Fl.Val.nat{n}}), Re.Val.tree(Fl.Val.nat{n}, True{})), a)) == Fl.Val.is_data(Fl.Val.ctor{k, Fl.Val.nat{n}}) : Bool}, good)
    case Fl.Val.u32{+u}:
      K.ff({Nt.Wd.is_data(Tree.word(Re.Ctor.tree(Fl.Val.length(Fl.Val.u32{u}), k, Fl.Val.is_data(Fl.Val.ctor{k, Fl.Val.u32{u}}), Re.Val.tree(Fl.Val.u32{u}, True{})), a)) == Fl.Val.is_data(Fl.Val.ctor{k, Fl.Val.u32{u}}) : Bool}, good)
    case Fl.Val.word{+n, +w}:
      K.ff({Nt.Wd.is_data(Tree.word(Re.Ctor.tree(Fl.Val.length(Fl.Val.word{n, w}), k, Fl.Val.is_data(Fl.Val.ctor{k, Fl.Val.word{n, w}}), Re.Val.tree(Fl.Val.word{n, w}, True{})), a)) == Fl.Val.is_data(Fl.Val.ctor{k, Fl.Val.word{n, w}}) : Bool}, good)
    case Fl.Val.odd{+j}:
      K.ff({Nt.Wd.is_data(Tree.word(Re.Ctor.tree(Fl.Val.length(Fl.Val.odd{j}), k, Fl.Val.is_data(Fl.Val.ctor{k, Fl.Val.odd{j}}), Re.Val.tree(Fl.Val.odd{j}, True{})), a)) == Fl.Val.is_data(Fl.Val.ctor{k, Fl.Val.odd{j}}) : Bool}, good)
    case Fl.Val.fun{+f, +us}:
      K.ff({Nt.Wd.is_data(Tree.word(Re.Ctor.tree(Fl.Val.length(Fl.Val.fun{f, us}), k, Fl.Val.is_data(Fl.Val.ctor{k, Fl.Val.fun{f, us}}), Re.Val.tree(Fl.Val.fun{f, us}, True{})), a)) == Fl.Val.is_data(Fl.Val.ctor{k, Fl.Val.fun{f, us}}) : Bool}, good)
    case Fl.Val.exp{+f, +us}:
      K.ff({Nt.Wd.is_data(Tree.word(Re.Ctor.tree(Fl.Val.length(Fl.Val.exp{f, us}), k, Fl.Val.is_data(Fl.Val.ctor{k, Fl.Val.exp{f, us}}), Re.Val.tree(Fl.Val.exp{f, us}, True{})), a)) == Fl.Val.is_data(Fl.Val.ctor{k, Fl.Val.exp{f, us}}) : Bool}, good)

def held.data(n: Nat, +w: Nt.Wd, +t: Nt.Cell, +f: Nt.Fn, +xs: Gc.Tree, +a: Ad, e: {Nt.Wd.is_data(w) == False{} : Bool}) -> {Nt.Wd.is_data(Tree.word(Re.Held.tree(n, w, t, f, xs), a)) == False{} : Bool}:
  match n:
    case 0n:
      e
    case 1n+_:
      cell.data(t, False{}, a)

# a word says whether its value is Data
def word.data(v: Fl.Val, +a: Ad, term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{}))) -> {Nt.Wd.is_data(Val.word(v, a)) == Fl.Val.is_data(v) : Bool}:
  match v:
    case Fl.Val.lab{+k}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{+q, +x, +z}:
      {==}
    case Fl.Val.ctor{+k, +vs}:
      fields.end(vs, k, a, K.and.r(Nat.is_lt(Fl.Val.length(vs), 16n), Re.Val.is_good(vs, Re.Place.fields{}), good))
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(+n)}:
      {==}
    case Fl.Val.u32{U32{+u}}:
      {==}
    case Fl.Val.word{0n, +w}:
      {==}
    case Fl.Val.word{1n+(+n), WCon{+b, +t}}:
      {==}
    case Fl.Val.odd{+k}:
      K.ff({Nt.Wd.is_data(Val.word(Fl.Val.odd{k}, a)) == Fl.Val.is_data(Fl.Val.odd{k}) : Bool}, term)
    case Fl.Val.fun{+f, +vs}:
      held.data(Fl.Val.length(vs), Nt.Wd.fun{f}, Nt.Cell.fun{}, f, Re.Val.tree(vs, True{}), a, {==})
    case Fl.Val.exp{+f, +vs}:
      held.data(Fl.Val.length(vs), Nt.Wd.exp{f}, Nt.Cell.exp{}, f, Re.Val.tree(vs, True{}), a, {==})
    case Fl.Val.nil{}:
      K.ff({Nt.Wd.is_data(Val.word(Fl.Val.nil{}, a)) == Fl.Val.is_data(Fl.Val.nil{}) : Bool}, term)
    case Fl.Val.con{+x, +z}:
      K.ff({Nt.Wd.is_data(Val.word(Fl.Val.con{x, z}, a)) == Fl.Val.is_data(Fl.Val.con{x, z}) : Bool}, term)

def seen.datum(d: Bool, t: Sl.Tree, +c: Nt.Cell, +p: Ad) -> {Nt.Test.run(Nt.Test.data{}, Ad.word(Sl.Tree.if(d, t), p, Nt.Wd.ptr{c, d, Ad.a(p), Ad.u(p)}), Nt.Wd.none{}) == Some{d} : Maybe<&2, Bool>}:
  match d t p:
    case False{} _ _:
      {==}
    case True{} Sl.Tree.none{} _:
      {==}
    case True{} Sl.Tree.leaf{} Ad{_, _, _, True{}, _}:
      {==}
    case True{} Sl.Tree.node{} Ad{_, _, _, True{}, _}:
      {==}
    case True{} Sl.Tree.leaf{} Ad{_, _, _, False{}, _}:
      {==}
    case True{} Sl.Tree.node{} Ad{_, _, _, False{}, _}:
      {==}

def cell.datum(t: Nt.Cell, +d: Bool, +p: Ad) -> {Nt.Test.run(Nt.Test.data{}, Cell.word(t, d, p), Nt.Wd.none{}) == Some{d} : Maybe<&2, Bool>}:
  match t:
    case Nt.Cell.ctor{+k, +n}:
      seen.datum(d, Sl.Tree.of(k, n), Nt.Cell.ctor{k, n}, p)
    case Nt.Cell.pair{_}:
      {==}
    case Nt.Cell.con{}:
      {==}
    case Nt.Cell.fun{}:
      {==}
    case Nt.Cell.exp{}:
      {==}
    case Nt.Cell.frame{}:
      {==}

def fields.data(vs: Fl.Val, +k: List<&2, Word(8n)>, +a: Ad, good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{}))) ->
  {Nt.Test.run(Nt.Test.data{}, Tree.word(Re.Ctor.tree(Fl.Val.length(vs), k, Fl.Val.is_data(Fl.Val.ctor{k, vs}), Re.Val.tree(vs, True{})), a), Nt.Wd.none{}) == Some{Fl.Val.is_data(Fl.Val.ctor{k, vs})} : Maybe<&2, Bool>}:
  match vs:
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+x, +z}:
      cell.datum(Nt.Cell.ctor{k, Fl.Val.length(Fl.Val.con{x, z})}, Fl.Val.is_data(Fl.Val.ctor{k, Fl.Val.con{x, z}}), a)
    case Fl.Val.lab{+k}:
      K.ff({Nt.Test.run(Nt.Test.data{}, Tree.word(Re.Ctor.tree(Fl.Val.length(Fl.Val.lab{k}), k, Fl.Val.is_data(Fl.Val.ctor{k, Fl.Val.lab{k}}), Re.Val.tree(Fl.Val.lab{k}, True{})), a), Nt.Wd.none{}) == Some{Fl.Val.is_data(Fl.Val.ctor{k, Fl.Val.lab{k}})} : Maybe<&2, Bool>}, good)
    case Fl.Val.rfl{}:
      K.ff({Nt.Test.run(Nt.Test.data{}, Tree.word(Re.Ctor.tree(Fl.Val.length(Fl.Val.rfl{}), k, Fl.Val.is_data(Fl.Val.ctor{k, Fl.Val.rfl{}}), Re.Val.tree(Fl.Val.rfl{}, True{})), a), Nt.Wd.none{}) == Some{Fl.Val.is_data(Fl.Val.ctor{k, Fl.Val.rfl{}})} : Maybe<&2, Bool>}, good)
    case Fl.Val.opq{}:
      K.ff({Nt.Test.run(Nt.Test.data{}, Tree.word(Re.Ctor.tree(Fl.Val.length(Fl.Val.opq{}), k, Fl.Val.is_data(Fl.Val.ctor{k, Fl.Val.opq{}}), Re.Val.tree(Fl.Val.opq{}, True{})), a), Nt.Wd.none{}) == Some{Fl.Val.is_data(Fl.Val.ctor{k, Fl.Val.opq{}})} : Maybe<&2, Bool>}, good)
    case Fl.Val.tup{+q, +x, +z}:
      K.ff({Nt.Test.run(Nt.Test.data{}, Tree.word(Re.Ctor.tree(Fl.Val.length(Fl.Val.tup{q, x, z}), k, Fl.Val.is_data(Fl.Val.ctor{k, Fl.Val.tup{q, x, z}}), Re.Val.tree(Fl.Val.tup{q, x, z}, True{})), a), Nt.Wd.none{}) == Some{Fl.Val.is_data(Fl.Val.ctor{k, Fl.Val.tup{q, x, z}})} : Maybe<&2, Bool>}, good)
    case Fl.Val.ctor{+j, +us}:
      K.ff({Nt.Test.run(Nt.Test.data{}, Tree.word(Re.Ctor.tree(Fl.Val.length(Fl.Val.ctor{j, us}), k, Fl.Val.is_data(Fl.Val.ctor{k, Fl.Val.ctor{j, us}}), Re.Val.tree(Fl.Val.ctor{j, us}, True{})), a), Nt.Wd.none{}) == Some{Fl.Val.is_data(Fl.Val.ctor{k, Fl.Val.ctor{j, us}})} : Maybe<&2, Bool>}, good)
    case Fl.Val.nat{+n}:
      K.ff({Nt.Test.run(Nt.Test.data{}, Tree.word(Re.Ctor.tree(Fl.Val.length(Fl.Val.nat{n}), k, Fl.Val.is_data(Fl.Val.ctor{k, Fl.Val.nat{n}}), Re.Val.tree(Fl.Val.nat{n}, True{})), a), Nt.Wd.none{}) == Some{Fl.Val.is_data(Fl.Val.ctor{k, Fl.Val.nat{n}})} : Maybe<&2, Bool>}, good)
    case Fl.Val.u32{+u}:
      K.ff({Nt.Test.run(Nt.Test.data{}, Tree.word(Re.Ctor.tree(Fl.Val.length(Fl.Val.u32{u}), k, Fl.Val.is_data(Fl.Val.ctor{k, Fl.Val.u32{u}}), Re.Val.tree(Fl.Val.u32{u}, True{})), a), Nt.Wd.none{}) == Some{Fl.Val.is_data(Fl.Val.ctor{k, Fl.Val.u32{u}})} : Maybe<&2, Bool>}, good)
    case Fl.Val.word{+n, +w}:
      K.ff({Nt.Test.run(Nt.Test.data{}, Tree.word(Re.Ctor.tree(Fl.Val.length(Fl.Val.word{n, w}), k, Fl.Val.is_data(Fl.Val.ctor{k, Fl.Val.word{n, w}}), Re.Val.tree(Fl.Val.word{n, w}, True{})), a), Nt.Wd.none{}) == Some{Fl.Val.is_data(Fl.Val.ctor{k, Fl.Val.word{n, w}})} : Maybe<&2, Bool>}, good)
    case Fl.Val.odd{+j}:
      K.ff({Nt.Test.run(Nt.Test.data{}, Tree.word(Re.Ctor.tree(Fl.Val.length(Fl.Val.odd{j}), k, Fl.Val.is_data(Fl.Val.ctor{k, Fl.Val.odd{j}}), Re.Val.tree(Fl.Val.odd{j}, True{})), a), Nt.Wd.none{}) == Some{Fl.Val.is_data(Fl.Val.ctor{k, Fl.Val.odd{j}})} : Maybe<&2, Bool>}, good)
    case Fl.Val.fun{+f, +us}:
      K.ff({Nt.Test.run(Nt.Test.data{}, Tree.word(Re.Ctor.tree(Fl.Val.length(Fl.Val.fun{f, us}), k, Fl.Val.is_data(Fl.Val.ctor{k, Fl.Val.fun{f, us}}), Re.Val.tree(Fl.Val.fun{f, us}, True{})), a), Nt.Wd.none{}) == Some{Fl.Val.is_data(Fl.Val.ctor{k, Fl.Val.fun{f, us}})} : Maybe<&2, Bool>}, good)
    case Fl.Val.exp{+f, +us}:
      K.ff({Nt.Test.run(Nt.Test.data{}, Tree.word(Re.Ctor.tree(Fl.Val.length(Fl.Val.exp{f, us}), k, Fl.Val.is_data(Fl.Val.ctor{k, Fl.Val.exp{f, us}}), Re.Val.tree(Fl.Val.exp{f, us}, True{})), a), Nt.Wd.none{}) == Some{Fl.Val.is_data(Fl.Val.ctor{k, Fl.Val.exp{f, us}})} : Maybe<&2, Bool>}, good)

def data.fun(n: Nat, +f: Nt.Fn, +xs: Gc.Tree, +a: Ad) -> {Nt.Test.run(Nt.Test.data{}, Tree.word(Re.Held.tree(n, Nt.Wd.fun{f}, Nt.Cell.fun{}, f, xs), a), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def data.exp(n: Nat, +f: Nt.Fn, +xs: Gc.Tree, +a: Ad) -> {Nt.Test.run(Nt.Test.data{}, Tree.word(Re.Held.tree(n, Nt.Wd.exp{f}, Nt.Cell.exp{}, f, xs), a), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def test.data(v: Fl.Val, +a: Ad, term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{}))) -> {Nt.Test.run(Nt.Test.data{}, Val.word(v, a), Nt.Wd.none{}) == Some{Fl.Val.is_data(v)} : Maybe<&2, Bool>}:
  match v:
    case Fl.Val.lab{+k}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{+q, +x, +z}:
      {==}
    case Fl.Val.ctor{+k, +vs}:
      fields.data(vs, k, a, K.and.r(Nat.is_lt(Fl.Val.length(vs), 16n), Re.Val.is_good(vs, Re.Place.fields{}), good))
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(+n)}:
      {==}
    case Fl.Val.u32{U32{+u}}:
      {==}
    case Fl.Val.word{0n, +w}:
      {==}
    case Fl.Val.word{1n+(+n), WCon{+b, +t}}:
      {==}
    case Fl.Val.odd{+k}:
      K.ff({Nt.Test.run(Nt.Test.data{}, Val.word(Fl.Val.odd{k}, a), Nt.Wd.none{}) == Some{Fl.Val.is_data(Fl.Val.odd{k})} : Maybe<&2, Bool>}, term)
    case Fl.Val.fun{+f, +vs}:
      data.fun(Fl.Val.length(vs), f, Re.Val.tree(vs, True{}), a)
    case Fl.Val.exp{+f, +vs}:
      data.exp(Fl.Val.length(vs), f, Re.Val.tree(vs, True{}), a)
    case Fl.Val.nil{}:
      K.ff({Nt.Test.run(Nt.Test.data{}, Val.word(Fl.Val.nil{}, a), Nt.Wd.none{}) == Some{Fl.Val.is_data(Fl.Val.nil{})} : Maybe<&2, Bool>}, term)
    case Fl.Val.con{+x, +z}:
      K.ff({Nt.Test.run(Nt.Test.data{}, Val.word(Fl.Val.con{x, z}, a), Nt.Wd.none{}) == Some{Fl.Val.is_data(Fl.Val.con{x, z})} : Maybe<&2, Bool>}, term)
