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
import ./good_list.bend as Gl
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ../../../Shared/proofs/split.bend as By
import ../../Runtime/proofs/arr_spec.bend as Arr
import ./terms.bend as Te
import ../../../Book/impl.bend as Im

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

def ptr.ctor(k1: List<&2, Word(8n)>, p: Nat, v: Fl.Val, +a: Ad) -> Nt.Wd:
  Nt.Wd.ptr{Nt.Cell.ctor{k1, 1n+p}, Fl.Val.is_data(v), Ad.a(a), Ad.u(a)}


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
      Ad.word(Sl.Tree.if(d, Sl.Tree.of(k, n)), p, Nt.Wd.ptr{t, d, Ad.a(p), Ad.u(p)})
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

def word.of(a0: Fl.Val, j2: Ad) -> Nt.Wd:
  Tree.word(Re.Tree.of(a0), j2)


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

def run.word(n: Nat, v: Fl.Val, i: Ad, wk: Nt.Wd, h: Ss.Here, x: Ss.Fix) -> Nt.Res:
  Nt.Ins.run(n, Te.If1.data(), [Val.word(v, i), wk], Ss.Here.state(h), Ss.Fix.fs(x))


def word.Q1(a: Fl.Val, b: Fl.Val, i: Ad) -> Nt.Wd:
  Val.word(Te.tup.Q1(a, b), i)


def number.word(v: Fl.Val, a: Ad) -> Maybe<&2, Nt.Number>:
  Nt.Wd.number(Val.word(v, a))


def run.is_ctor(v: Fl.Val, j: Ad) -> Maybe<&2, Bool>:
  Nt.Test.run(Nt.Test.is_ctor{}, Val.word(v, j), Nt.Wd.none{})


def run.data(v: Fl.Val, i: Ad) -> Maybe<&2, Bool>:
  Nt.Test.run(Nt.Test.data{}, Val.word(v, i), Nt.Wd.none{})


def word.con(c: Fl.Val, b: Fl.Val, a: Ad) -> Nt.Wd:
  Val.word(Fl.Val.con{c, b}, a)


def word.tup(a: Fl.Val, b: Fl.Val, i: Ad) -> Nt.Wd:
  Val.word(Fl.Val.tup{Im.Quan.Q2{}, a, b}, i)


def holds.of(h: Ss.Here, +v: Fl.Val, a: Ad) -> Data:
  Ss.Here.holds(h, Re.Tree.of(v), Val.word(v, a))


def leaf.word(h: Ss.Here, +u: Nt.Wd, +w: Nt.Wd, holds: Ss.Here.holds(h, Gc.Tree.leaf{u}, w)) -> {w == u : Nt.Wd}:
  match h:
    case Ss.Here{+m, _, _, +new, +old}:
      {\{Tuple: e => _ => Equal.sym(Nt.Wd, u, w, e); \{}} : @h2: Gc.Holds(Gc.Tree.leaf{u}, m, new, old, w) -> {w == u : Nt.Wd}}(Ah.leaf(u, m, new, old, w, holds))

# what is known of the word w at p
def Is.word(+t: Nt.Cell, +d: Bool, +w: Nt.Wd) -> Data:
  Hp.Ex(Ad, p => {w == Cell.word(t, d, p) : Nt.Wd})

def tree.word(z: Gc.Tree, +h: Ss.Here, +w: Nt.Wd, value: K.Yes(Sh.Is.value(z)), +holds: Ss.Here.holds(h, z, w)) -> Hp.Ex(Ad, a => {w == Tree.word(z, a) : Nt.Wd}):
  match z:
    case Gc.Tree.leaf{+u}:
      (Ad.cell(0n), leaf.word(h, u, w, holds))
    case Gc.Tree.cell{+t, +d, +zs}:
      match h:
        case Ss.Here{+m, _, _, +new, +old}:
          {\{Inl: \{Tuple: +ds => \{Tuple: +a4 => \{Tuple: +s => \{Tuple: +k => \{Tuple: +u4 => \{Tuple: e => \{Tuple: _ => r => (%Equal.sym(Nt.Wd, w, Nt.Wd.arr{a4, s, k, u4}, e) : Is.word(t, d, _); {\{Tuple: et => ed => (%Equal.sym(Nt.Cell, t, Ah.Cell.flat(k), et) : Is.word(_, d, Nt.Wd.arr{a4, s, k, u4}); %Equal.sym(Bool, d, True{}, ed) : Is.word(Ah.Cell.flat(k), _, Nt.Wd.arr{a4, s, k, u4}); By.nat(k, k2 => Is.word(Ah.Cell.flat(k2), True{}, Nt.Wd.arr{a4, s, k2, u4}), (Ad{a4, s, 0n, True{}, u4}, {==}), +p => (Ad{a4, s, p, True{}, u4}, {==}))); \{}} : @h2: Gc.And({t == Ah.Cell.flat(k) : Nt.Cell}, K.Yes(d)) -> Is.word(t, d, Nt.Wd.arr{a4, s, k, u4})}(Ah.arr.shape(ds, a4, s, k, t, d, zs, r))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{Inr: c => {\{Tuple: +a2 => \{Tuple: +u2 => e2 => (Ad.ptr(a2, u2), Equal.trans(Nt.Wd, w, Nt.Wd.ptr{t, d, a2, u2}, Cell.word(t, d, Ad.ptr(a2, u2)), e2, {\{Nt.Cell.ctor: +k3 => +n => {\{Sl.Tree.none: {==}; \{Sl.Tree.leaf: {==}; \{Sl.Tree.node: {==}; \{}}}} : @t2: Sl.Tree -> {Nt.Wd.ptr{Nt.Cell.ctor{k3, n}, d, a2, u2} == Ad.word(t2, Ad.ptr(a2, u2), Nt.Wd.ptr{Nt.Cell.ctor{k3, n}, d, a2, u2}) : Nt.Wd}}(Sl.Tree.if(d, Sl.Tree.of(k3, n))); \{Nt.Cell.pair: _ => {==}; \{Nt.Cell.con: {==}; \{Nt.Cell.fun: {==}; \{Nt.Cell.exp: {==}; \{Nt.Cell.frame: {==}; \{}}}}}}} : @t3: Nt.Cell -> {Nt.Wd.ptr{t3, d, a2, u2} == Cell.word(t3, d, Ad.ptr(a2, u2)) : Nt.Wd}}(t))); \{}}; \{}} : @h3: Hp.Ex(Nat, a3 => Hp.Ex(Bool, u3 => {w == Nt.Wd.ptr{t, d, a3, u3} : Nt.Wd})) -> Is.word(t, d, w)}(Ah.pointer(t, d, zs, m, new, old, w, c)); \{}}} : @h4: Gc.Alt(Ah.Flat(Gc.Tree.cell{t, d, zs}, m, w), Ah.Cell(t, d, zs, m, new, old, w)) -> Is.word(t, d, w)}(Ah.open(t, d, zs, m, new, old, w, holds))
    case Gc.Tree.nil{}:
      K.ff(Hp.Ex(Ad, a => {w == Tree.word(z, a) : Nt.Wd}), value)
    case Gc.Tree.con{_, _}:
      K.ff(Hp.Ex(Ad, a => {w == Tree.word(z, a) : Nt.Wd}), value)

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

def test.exp(+v: Fl.Val, +a: Ad, +y: Nt.Wd, term: K.Yes(Fl.Val.is_term(v))) -> {Nt.Test.run(Nt.Test.exp{}, Val.word(v, a), y) == Some{Is.exp(v)} : Maybe<&2, Bool>}:
  match v:
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{+k, +vs}:
      By.nat(Fl.Val.length(vs), n => {Nt.Test.run(Nt.Test.exp{}, Tree.word(Re.tree.is_data(n, k, v, vs), a), y) == Some{False{}} : Maybe<&2, Bool>}, {==}, +p => either(w => {Nt.Test.run(Nt.Test.exp{}, w, y) == Some{False{}} : Maybe<&2, Bool>}, Te.if.is_data(v, k, p), a, ptr.ctor(k, p, v, a), {==}, b => s => j => u0 => {==}))
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(_)}:
      {==}
    case Fl.Val.u32{U32{_}}:
      {==}
    case Fl.Val.word{0n, _}:
      {==}
    case Fl.Val.word{1n+(_), WCon{_, _}}:
      {==}
    case Fl.Val.odd{_}:
      K.ff({Nt.Test.run(Nt.Test.exp{}, Val.word(v, a), y) == Some{Is.exp(v)} : Maybe<&2, Bool>}, term)
    case Fl.Val.fun{+f, +vs}:
      By.nat(Fl.Val.length(vs), n2 => {Nt.Test.run(Nt.Test.exp{}, Tree.word(Re.tree.fun(n2, f, vs), a), y) == Some{False{}} : Maybe<&2, Bool>}, {==}, _ => {==})
    case Fl.Val.exp{+f, +vs}:
      By.nat(Fl.Val.length(vs), n3 => {Nt.Test.run(Nt.Test.exp{}, Tree.word(Re.tree.exp(n3, f, vs), a), y) == Some{True{}} : Maybe<&2, Bool>}, {==}, _ => {==})
    case Fl.Val.nil{}:
      K.ff({Nt.Test.run(Nt.Test.exp{}, Val.word(v, a), y) == Some{Is.exp(v)} : Maybe<&2, Bool>}, term)
    case Fl.Val.con{_, _}:
      K.ff({Nt.Test.run(Nt.Test.exp{}, Val.word(v, a), y) == Some{Is.exp(v)} : Maybe<&2, Bool>}, term)

def test.fun(+v: Fl.Val, +a: Ad, +y: Nt.Wd, term: K.Yes(Fl.Val.is_term(v))) -> {Nt.Test.run(Nt.Test.fun{}, Val.word(v, a), y) == Some{Is.fun(v)} : Maybe<&2, Bool>}:
  match v:
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{+k, +vs}:
      By.nat(Fl.Val.length(vs), n => {Nt.Test.run(Nt.Test.fun{}, Tree.word(Re.tree.is_data(n, k, v, vs), a), y) == Some{False{}} : Maybe<&2, Bool>}, {==}, +p => either(w => {Nt.Test.run(Nt.Test.fun{}, w, y) == Some{False{}} : Maybe<&2, Bool>}, Te.if.is_data(v, k, p), a, ptr.ctor(k, p, v, a), {==}, b => s => j => u0 => {==}))
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(_)}:
      {==}
    case Fl.Val.u32{U32{_}}:
      {==}
    case Fl.Val.word{0n, _}:
      {==}
    case Fl.Val.word{1n+(_), WCon{_, _}}:
      {==}
    case Fl.Val.odd{_}:
      K.ff({Nt.Test.run(Nt.Test.fun{}, Val.word(v, a), y) == Some{Is.fun(v)} : Maybe<&2, Bool>}, term)
    case Fl.Val.fun{+f, +vs}:
      By.nat(Fl.Val.length(vs), n2 => {Nt.Test.run(Nt.Test.fun{}, Tree.word(Re.tree.fun(n2, f, vs), a), y) == Some{True{}} : Maybe<&2, Bool>}, {==}, _ => {==})
    case Fl.Val.exp{+f, +vs}:
      By.nat(Fl.Val.length(vs), n3 => {Nt.Test.run(Nt.Test.fun{}, Tree.word(Re.tree.exp(n3, f, vs), a), y) == Some{False{}} : Maybe<&2, Bool>}, {==}, _ => {==})
    case Fl.Val.nil{}:
      K.ff({Nt.Test.run(Nt.Test.fun{}, Val.word(v, a), y) == Some{Is.fun(v)} : Maybe<&2, Bool>}, term)
    case Fl.Val.con{_, _}:
      K.ff({Nt.Test.run(Nt.Test.fun{}, Val.word(v, a), y) == Some{Is.fun(v)} : Maybe<&2, Bool>}, term)

def test.rfl(+v: Fl.Val, +a: Ad, +y: Nt.Wd, term: K.Yes(Fl.Val.is_term(v))) -> {Nt.Test.run(Nt.Test.rfl{}, Val.word(v, a), y) == Some{Is.rfl(v)} : Maybe<&2, Bool>}:
  match v:
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{+k, +vs}:
      By.nat(Fl.Val.length(vs), n => {Nt.Test.run(Nt.Test.rfl{}, Tree.word(Re.tree.is_data(n, k, v, vs), a), y) == Some{False{}} : Maybe<&2, Bool>}, {==}, +p => either(w => {Nt.Test.run(Nt.Test.rfl{}, w, y) == Some{False{}} : Maybe<&2, Bool>}, Te.if.is_data(v, k, p), a, ptr.ctor(k, p, v, a), {==}, b => s => j => u0 => {==}))
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(_)}:
      {==}
    case Fl.Val.u32{U32{_}}:
      {==}
    case Fl.Val.word{0n, _}:
      {==}
    case Fl.Val.word{1n+(_), WCon{_, _}}:
      {==}
    case Fl.Val.odd{_}:
      K.ff({Nt.Test.run(Nt.Test.rfl{}, Val.word(v, a), y) == Some{Is.rfl(v)} : Maybe<&2, Bool>}, term)
    case Fl.Val.fun{+f, +vs}:
      By.nat(Fl.Val.length(vs), n2 => {Nt.Test.run(Nt.Test.rfl{}, Tree.word(Re.tree.fun(n2, f, vs), a), y) == Some{False{}} : Maybe<&2, Bool>}, {==}, _ => {==})
    case Fl.Val.exp{+f, +vs}:
      By.nat(Fl.Val.length(vs), n3 => {Nt.Test.run(Nt.Test.rfl{}, Tree.word(Re.tree.exp(n3, f, vs), a), y) == Some{False{}} : Maybe<&2, Bool>}, {==}, _ => {==})
    case Fl.Val.nil{}:
      K.ff({Nt.Test.run(Nt.Test.rfl{}, Val.word(v, a), y) == Some{Is.rfl(v)} : Maybe<&2, Bool>}, term)
    case Fl.Val.con{_, _}:
      K.ff({Nt.Test.run(Nt.Test.rfl{}, Val.word(v, a), y) == Some{Is.rfl(v)} : Maybe<&2, Bool>}, term)

def test.label(+v: Fl.Val, +a: Ad, +y: Nt.Wd, term: K.Yes(Fl.Val.is_term(v))) -> {Nt.Test.run(Nt.Test.is_lab{}, Val.word(v, a), y) == Some{Is.label(v)} : Maybe<&2, Bool>}:
  match v:
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{+k, +vs}:
      By.nat(Fl.Val.length(vs), n => {Nt.Test.run(Nt.Test.is_lab{}, Tree.word(Re.tree.is_data(n, k, v, vs), a), y) == Some{False{}} : Maybe<&2, Bool>}, {==}, +p => either(w => {Nt.Test.run(Nt.Test.is_lab{}, w, y) == Some{False{}} : Maybe<&2, Bool>}, Te.if.is_data(v, k, p), a, ptr.ctor(k, p, v, a), {==}, b => s => j => u0 => {==}))
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(_)}:
      {==}
    case Fl.Val.u32{U32{_}}:
      {==}
    case Fl.Val.word{0n, _}:
      {==}
    case Fl.Val.word{1n+(_), WCon{_, _}}:
      {==}
    case Fl.Val.odd{_}:
      K.ff({Nt.Test.run(Nt.Test.is_lab{}, Val.word(v, a), y) == Some{Is.label(v)} : Maybe<&2, Bool>}, term)
    case Fl.Val.fun{+f, +vs}:
      By.nat(Fl.Val.length(vs), n2 => {Nt.Test.run(Nt.Test.is_lab{}, Tree.word(Re.tree.fun(n2, f, vs), a), y) == Some{False{}} : Maybe<&2, Bool>}, {==}, _ => {==})
    case Fl.Val.exp{+f, +vs}:
      By.nat(Fl.Val.length(vs), n3 => {Nt.Test.run(Nt.Test.is_lab{}, Tree.word(Re.tree.exp(n3, f, vs), a), y) == Some{False{}} : Maybe<&2, Bool>}, {==}, _ => {==})
    case Fl.Val.nil{}:
      K.ff({Nt.Test.run(Nt.Test.is_lab{}, Val.word(v, a), y) == Some{Is.label(v)} : Maybe<&2, Bool>}, term)
    case Fl.Val.con{_, _}:
      K.ff({Nt.Test.run(Nt.Test.is_lab{}, Val.word(v, a), y) == Some{Is.label(v)} : Maybe<&2, Bool>}, term)

def test.lab(+v: Fl.Val, +j: List<&2, Word(8n)>, +a: Ad, +y: Nt.Wd, term: K.Yes(Fl.Val.is_term(v))) -> {Nt.Test.run(Nt.Test.lab{j}, Val.word(v, a), y) == Some{Is.lab(v, j)} : Maybe<&2, Bool>}:
  match v:
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{+k, +vs}:
      {\{Zero: {==}; \{Succ: +p => either(w => {Nt.Test.run(Nt.Test.lab{j}, w, y) == Some{False{}} : Maybe<&2, Bool>}, Te.if.is_data(v, k, p), a, ptr.ctor(k, p, v, a), {==}, b => s => j2 => u0 => {==}); \{}}} : @n3: Nat -> {Nt.Test.run(Nt.Test.lab{j}, Tree.word(Re.tree.is_data(n3, k, v, vs), a), y) == Some{False{}} : Maybe<&2, Bool>}}(Fl.Val.length(vs))
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(_)}:
      {==}
    case Fl.Val.u32{U32{_}}:
      {==}
    case Fl.Val.word{0n, _}:
      {==}
    case Fl.Val.word{1n+(_), WCon{_, _}}:
      {==}
    case Fl.Val.odd{_}:
      K.ff({Nt.Test.run(Nt.Test.lab{j}, Val.word(v, a), y) == Some{Is.lab(v, j)} : Maybe<&2, Bool>}, term)
    case Fl.Val.fun{+f, +vs}:
      By.nat(Fl.Val.length(vs), n => {Nt.Test.run(Nt.Test.lab{j}, Tree.word(Re.tree.fun(n, f, vs), a), y) == Some{False{}} : Maybe<&2, Bool>}, {==}, _ => {==})
    case Fl.Val.exp{+f, +vs}:
      By.nat(Fl.Val.length(vs), n2 => {Nt.Test.run(Nt.Test.lab{j}, Tree.word(Re.tree.exp(n2, f, vs), a), y) == Some{False{}} : Maybe<&2, Bool>}, {==}, _ => {==})
    case Fl.Val.nil{}:
      K.ff({Nt.Test.run(Nt.Test.lab{j}, Val.word(v, a), y) == Some{Is.lab(v, j)} : Maybe<&2, Bool>}, term)
    case Fl.Val.con{_, _}:
      K.ff({Nt.Test.run(Nt.Test.lab{j}, Val.word(v, a), y) == Some{Is.lab(v, j)} : Maybe<&2, Bool>}, term)

def test.small(+v: Fl.Val, +a: Ad, +y: Nt.Wd, term: K.Yes(Fl.Val.is_term(v))) -> {Nt.Test.run(Nt.Test.small{}, Val.word(v, a), y) == Some{Is.small(v)} : Maybe<&2, Bool>}:
  match v:
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{+k, +vs}:
      By.nat(Fl.Val.length(vs), n => {Nt.Test.run(Nt.Test.small{}, Tree.word(Re.tree.is_data(n, k, v, vs), a), y) == Some{False{}} : Maybe<&2, Bool>}, {==}, +p => either(w => {Nt.Test.run(Nt.Test.small{}, w, y) == Some{False{}} : Maybe<&2, Bool>}, Te.if.is_data(v, k, p), a, ptr.ctor(k, p, v, a), {==}, b => s => j => u0 => {==}))
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(_)}:
      {==}
    case Fl.Val.u32{U32{_}}:
      {==}
    case Fl.Val.word{0n, _}:
      {==}
    case Fl.Val.word{1n+(_), WCon{_, _}}:
      {==}
    case Fl.Val.odd{_}:
      K.ff({Nt.Test.run(Nt.Test.small{}, Val.word(v, a), y) == Some{Is.small(v)} : Maybe<&2, Bool>}, term)
    case Fl.Val.fun{+f, +vs}:
      By.nat(Fl.Val.length(vs), n2 => {Nt.Test.run(Nt.Test.small{}, Tree.word(Re.tree.fun(n2, f, vs), a), y) == Some{False{}} : Maybe<&2, Bool>}, {==}, _ => {==})
    case Fl.Val.exp{+f, +vs}:
      By.nat(Fl.Val.length(vs), n3 => {Nt.Test.run(Nt.Test.small{}, Tree.word(Re.tree.exp(n3, f, vs), a), y) == Some{False{}} : Maybe<&2, Bool>}, {==}, _ => {==})
    case Fl.Val.nil{}:
      K.ff({Nt.Test.run(Nt.Test.small{}, Val.word(v, a), y) == Some{Is.small(v)} : Maybe<&2, Bool>}, term)
    case Fl.Val.con{_, _}:
      K.ff({Nt.Test.run(Nt.Test.small{}, Val.word(v, a), y) == Some{Is.small(v)} : Maybe<&2, Bool>}, term)

def test.pair(+v: Fl.Val, +a: Ad, +y: Nt.Wd, term: K.Yes(Fl.Val.is_term(v))) -> {Nt.Test.run(Nt.Test.is_pair{}, Val.word(v, a), y) == Some{Ss.Is.pair(v)} : Maybe<&2, Bool>}:
  match v:
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{+k, +vs}:
      By.nat(Fl.Val.length(vs), n => {Nt.Test.run(Nt.Test.is_pair{}, Tree.word(Re.tree.is_data(n, k, v, vs), a), y) == Some{False{}} : Maybe<&2, Bool>}, {==}, +p => either(w => {Nt.Test.run(Nt.Test.is_pair{}, w, y) == Some{False{}} : Maybe<&2, Bool>}, Te.if.is_data(v, k, p), a, ptr.ctor(k, p, v, a), {==}, b => s => j => u0 => {==}))
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(_)}:
      {==}
    case Fl.Val.u32{U32{_}}:
      {==}
    case Fl.Val.word{0n, _}:
      {==}
    case Fl.Val.word{1n+(_), WCon{_, _}}:
      {==}
    case Fl.Val.odd{_}:
      K.ff({Nt.Test.run(Nt.Test.is_pair{}, Val.word(v, a), y) == Some{Ss.Is.pair(v)} : Maybe<&2, Bool>}, term)
    case Fl.Val.fun{+f, +vs}:
      By.nat(Fl.Val.length(vs), n2 => {Nt.Test.run(Nt.Test.is_pair{}, Tree.word(Re.tree.fun(n2, f, vs), a), y) == Some{False{}} : Maybe<&2, Bool>}, {==}, _ => {==})
    case Fl.Val.exp{+f, +vs}:
      By.nat(Fl.Val.length(vs), n3 => {Nt.Test.run(Nt.Test.is_pair{}, Tree.word(Re.tree.exp(n3, f, vs), a), y) == Some{False{}} : Maybe<&2, Bool>}, {==}, _ => {==})
    case Fl.Val.nil{}:
      K.ff({Nt.Test.run(Nt.Test.is_pair{}, Val.word(v, a), y) == Some{Ss.Is.pair(v)} : Maybe<&2, Bool>}, term)
    case Fl.Val.con{_, _}:
      K.ff({Nt.Test.run(Nt.Test.is_pair{}, Val.word(v, a), y) == Some{Ss.Is.pair(v)} : Maybe<&2, Bool>}, term)

def test.is_ctor(+v: Fl.Val, +a: Ad, +y: Nt.Wd, term: K.Yes(Fl.Val.is_term(v))) -> {Nt.Test.run(Nt.Test.is_ctor{}, Val.word(v, a), y) == Some{Is.ctor(v)} : Maybe<&2, Bool>}:
  match v:
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{+k, +vs}:
      By.nat(Fl.Val.length(vs), n => {Nt.Test.run(Nt.Test.is_ctor{}, Tree.word(Re.tree.is_data(n, k, v, vs), a), y) == Some{True{}} : Maybe<&2, Bool>}, {==}, +p => either(w => {Nt.Test.run(Nt.Test.is_ctor{}, w, y) == Some{True{}} : Maybe<&2, Bool>}, Te.if.is_data(v, k, p), a, ptr.ctor(k, p, v, a), {==}, b => s => j => u0 => {==}))
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(_)}:
      {==}
    case Fl.Val.u32{U32{_}}:
      {==}
    case Fl.Val.word{0n, _}:
      {==}
    case Fl.Val.word{1n+(_), WCon{_, _}}:
      {==}
    case Fl.Val.odd{_}:
      K.ff({Nt.Test.run(Nt.Test.is_ctor{}, Val.word(v, a), y) == Some{Is.ctor(v)} : Maybe<&2, Bool>}, term)
    case Fl.Val.fun{+f, +vs}:
      By.nat(Fl.Val.length(vs), n2 => {Nt.Test.run(Nt.Test.is_ctor{}, Tree.word(Re.tree.fun(n2, f, vs), a), y) == Some{False{}} : Maybe<&2, Bool>}, {==}, _ => {==})
    case Fl.Val.exp{+f, +vs}:
      By.nat(Fl.Val.length(vs), n3 => {Nt.Test.run(Nt.Test.is_ctor{}, Tree.word(Re.tree.exp(n3, f, vs), a), y) == Some{False{}} : Maybe<&2, Bool>}, {==}, _ => {==})
    case Fl.Val.nil{}:
      K.ff({Nt.Test.run(Nt.Test.is_ctor{}, Val.word(v, a), y) == Some{Is.ctor(v)} : Maybe<&2, Bool>}, term)
    case Fl.Val.con{_, _}:
      K.ff({Nt.Test.run(Nt.Test.is_ctor{}, Val.word(v, a), y) == Some{Is.ctor(v)} : Maybe<&2, Bool>}, term)

def test.num(+v: Fl.Val, +t0: Nt.Num, +a: Ad, +y: Nt.Wd, term: K.Yes(Fl.Val.is_term(v))) -> {Nt.Test.run(Nt.Test.num{t0}, Val.word(v, a), y) == Some{Fl.Val.is_num(t0, v)} : Maybe<&2, Bool>}:
  match v:
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{+k, +vs}:
      By.nat(Fl.Val.length(vs), n => {Nt.Test.run(Nt.Test.num{t0}, Tree.word(Re.tree.is_data(n, k, v, vs), a), y) == Some{False{}} : Maybe<&2, Bool>}, {==}, +p => either(w => {Nt.Test.run(Nt.Test.num{t0}, w, y) == Some{False{}} : Maybe<&2, Bool>}, Te.if.is_data(v, k, p), a, ptr.ctor(k, p, v, a), {==}, b => s => j => u0 => {==}))
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(_)}:
      {==}
    case Fl.Val.u32{U32{_}}:
      {==}
    case Fl.Val.word{0n, _}:
      {==}
    case Fl.Val.word{1n+(_), WCon{_, _}}:
      {==}
    case Fl.Val.odd{_}:
      K.ff({Nt.Test.run(Nt.Test.num{t0}, Val.word(v, a), y) == Some{Fl.Val.is_num(t0, v)} : Maybe<&2, Bool>}, term)
    case Fl.Val.fun{+f, +vs}:
      By.nat(Fl.Val.length(vs), n2 => {Nt.Test.run(Nt.Test.num{t0}, Tree.word(Re.tree.fun(n2, f, vs), a), y) == Some{False{}} : Maybe<&2, Bool>}, {==}, _ => {==})
    case Fl.Val.exp{+f, +vs}:
      By.nat(Fl.Val.length(vs), n3 => {Nt.Test.run(Nt.Test.num{t0}, Tree.word(Re.tree.exp(n3, f, vs), a), y) == Some{False{}} : Maybe<&2, Bool>}, {==}, _ => {==})
    case Fl.Val.nil{}:
      K.ff({Nt.Test.run(Nt.Test.num{t0}, Val.word(v, a), y) == Some{Fl.Val.is_num(t0, v)} : Maybe<&2, Bool>}, term)
    case Fl.Val.con{_, _}:
      K.ff({Nt.Test.run(Nt.Test.num{t0}, Val.word(v, a), y) == Some{Fl.Val.is_num(t0, v)} : Maybe<&2, Bool>}, term)

def test.none(+v: Fl.Val, +a: Ad, +y: Nt.Wd, term: K.Yes(Fl.Val.is_term(v))) -> {Nt.Test.run(Nt.Test.none{}, Val.word(v, a), y) == Some{False{}} : Maybe<&2, Bool>}:
  match v:
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{+k, +vs}:
      By.nat(Fl.Val.length(vs), n => {Nt.Test.run(Nt.Test.none{}, Tree.word(Re.tree.is_data(n, k, v, vs), a), y) == Some{False{}} : Maybe<&2, Bool>}, {==}, +p => either(w => {Nt.Test.run(Nt.Test.none{}, w, y) == Some{False{}} : Maybe<&2, Bool>}, Te.if.is_data(v, k, p), a, ptr.ctor(k, p, v, a), {==}, b => s => j => u0 => {==}))
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(_)}:
      {==}
    case Fl.Val.u32{U32{_}}:
      {==}
    case Fl.Val.word{0n, _}:
      {==}
    case Fl.Val.word{1n+(_), WCon{_, _}}:
      {==}
    case Fl.Val.odd{_}:
      K.ff({Nt.Test.run(Nt.Test.none{}, Val.word(v, a), y) == Some{False{}} : Maybe<&2, Bool>}, term)
    case Fl.Val.fun{+f, +vs}:
      By.nat(Fl.Val.length(vs), n2 => {Nt.Test.run(Nt.Test.none{}, Tree.word(Re.tree.fun(n2, f, vs), a), y) == Some{False{}} : Maybe<&2, Bool>}, {==}, _ => {==})
    case Fl.Val.exp{+f, +vs}:
      By.nat(Fl.Val.length(vs), n3 => {Nt.Test.run(Nt.Test.none{}, Tree.word(Re.tree.exp(n3, f, vs), a), y) == Some{False{}} : Maybe<&2, Bool>}, {==}, _ => {==})
    case Fl.Val.nil{}:
      K.ff({Nt.Test.run(Nt.Test.none{}, Val.word(v, a), y) == Some{False{}} : Maybe<&2, Bool>}, term)
    case Fl.Val.con{_, _}:
      K.ff({Nt.Test.run(Nt.Test.none{}, Val.word(v, a), y) == Some{False{}} : Maybe<&2, Bool>}, term)

def test.nil(+v: Fl.Val, +a: Ad, +y: Nt.Wd, term: K.Yes(Fl.Val.is_term(v))) -> {Nt.Test.run(Nt.Test.nil{}, Val.word(v, a), y) == Some{False{}} : Maybe<&2, Bool>}:
  match v:
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{+k, +vs}:
      By.nat(Fl.Val.length(vs), n => {Nt.Test.run(Nt.Test.nil{}, Tree.word(Re.tree.is_data(n, k, v, vs), a), y) == Some{False{}} : Maybe<&2, Bool>}, {==}, +p => either(w => {Nt.Test.run(Nt.Test.nil{}, w, y) == Some{False{}} : Maybe<&2, Bool>}, Te.if.is_data(v, k, p), a, ptr.ctor(k, p, v, a), {==}, b => s => j => u0 => {==}))
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(_)}:
      {==}
    case Fl.Val.u32{U32{_}}:
      {==}
    case Fl.Val.word{0n, _}:
      {==}
    case Fl.Val.word{1n+(_), WCon{_, _}}:
      {==}
    case Fl.Val.odd{_}:
      K.ff({Nt.Test.run(Nt.Test.nil{}, Val.word(v, a), y) == Some{False{}} : Maybe<&2, Bool>}, term)
    case Fl.Val.fun{+f, +vs}:
      By.nat(Fl.Val.length(vs), n2 => {Nt.Test.run(Nt.Test.nil{}, Tree.word(Re.tree.fun(n2, f, vs), a), y) == Some{False{}} : Maybe<&2, Bool>}, {==}, _ => {==})
    case Fl.Val.exp{+f, +vs}:
      By.nat(Fl.Val.length(vs), n3 => {Nt.Test.run(Nt.Test.nil{}, Tree.word(Re.tree.exp(n3, f, vs), a), y) == Some{False{}} : Maybe<&2, Bool>}, {==}, _ => {==})
    case Fl.Val.nil{}:
      K.ff({Nt.Test.run(Nt.Test.nil{}, Val.word(v, a), y) == Some{False{}} : Maybe<&2, Bool>}, term)
    case Fl.Val.con{_, _}:
      K.ff({Nt.Test.run(Nt.Test.nil{}, Val.word(v, a), y) == Some{False{}} : Maybe<&2, Bool>}, term)

def test.con(+v: Fl.Val, +a: Ad, +y: Nt.Wd, term: K.Yes(Fl.Val.is_term(v))) -> {Nt.Test.run(Nt.Test.con{}, Val.word(v, a), y) == Some{False{}} : Maybe<&2, Bool>}:
  match v:
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{+k, +vs}:
      By.nat(Fl.Val.length(vs), n => {Nt.Test.run(Nt.Test.con{}, Tree.word(Re.tree.is_data(n, k, v, vs), a), y) == Some{False{}} : Maybe<&2, Bool>}, {==}, +p => either(w => {Nt.Test.run(Nt.Test.con{}, w, y) == Some{False{}} : Maybe<&2, Bool>}, Te.if.is_data(v, k, p), a, ptr.ctor(k, p, v, a), {==}, b => s => j => u0 => {==}))
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(_)}:
      {==}
    case Fl.Val.u32{U32{_}}:
      {==}
    case Fl.Val.word{0n, _}:
      {==}
    case Fl.Val.word{1n+(_), WCon{_, _}}:
      {==}
    case Fl.Val.odd{_}:
      K.ff({Nt.Test.run(Nt.Test.con{}, Val.word(v, a), y) == Some{False{}} : Maybe<&2, Bool>}, term)
    case Fl.Val.fun{+f, +vs}:
      By.nat(Fl.Val.length(vs), n2 => {Nt.Test.run(Nt.Test.con{}, Tree.word(Re.tree.fun(n2, f, vs), a), y) == Some{False{}} : Maybe<&2, Bool>}, {==}, _ => {==})
    case Fl.Val.exp{+f, +vs}:
      By.nat(Fl.Val.length(vs), n3 => {Nt.Test.run(Nt.Test.con{}, Tree.word(Re.tree.exp(n3, f, vs), a), y) == Some{False{}} : Maybe<&2, Bool>}, {==}, _ => {==})
    case Fl.Val.nil{}:
      K.ff({Nt.Test.run(Nt.Test.con{}, Val.word(v, a), y) == Some{False{}} : Maybe<&2, Bool>}, term)
    case Fl.Val.con{_, _}:
      K.ff({Nt.Test.run(Nt.Test.con{}, Val.word(v, a), y) == Some{False{}} : Maybe<&2, Bool>}, term)

# Numbers and constructors
# ------------------------

# the name of a constructor, and how many fields it has
def View.label(c: Maybe<&2, Fl.View>) -> Maybe<&2, List<&2, Word(8n)>>:
  match c:
    case Some{Fl.View{k, _}}:
      Some{k}
    case None{}:
      c

def is.label(u: Fl.Val, k: List<&2, Word(8n)>) -> Bool:
  Nt.Label.is(View.label(Fl.Val.view(u)), k)


def View.count(c: Maybe<&2, Fl.View>) -> Nat:
  match c:
    case Some{Fl.View{_, vs}}:
      Fl.Val.length(vs)
    case None{}:
      0n

def word.label(v: Fl.Val, +a: Nat, +uc: Bool, term: K.Yes(Fl.Val.is_term(v))) -> {Nt.Wd.label(Val.cell(v, a, uc)) == View.label(Fl.Val.view(v)) : Maybe<&2, List<&2, Word(8n)>>}:
  match v:
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{+k, +vs}:
      By.nat(Fl.Val.length(vs), n => {Nt.Wd.label(Tree.cell(Re.tree.is_data(n, k, v, vs), a, uc)) == Some{k} : Maybe<&2, List<&2, Word(8n)>>}, {==}, _ => {==})
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(_)}:
      {==}
    case Fl.Val.u32{U32{_}}:
      {==}
    case Fl.Val.word{0n, _}:
      {==}
    case Fl.Val.word{1n+(_), WCon{_, _}}:
      {==}
    case Fl.Val.odd{_}:
      K.ff({Nt.Wd.label(Val.cell(v, a, uc)) == View.label(Fl.Val.view(v)) : Maybe<&2, List<&2, Word(8n)>>}, term)
    case Fl.Val.fun{+f, +vs}:
      By.nat(Fl.Val.length(vs), n2 => {Nt.Wd.label(Tree.cell(Re.tree.fun(n2, f, vs), a, uc)) == None{} : Maybe<&2, List<&2, Word(8n)>>}, {==}, _ => {==})
    case Fl.Val.exp{+f, +vs}:
      By.nat(Fl.Val.length(vs), n3 => {Nt.Wd.label(Tree.cell(Re.tree.exp(n3, f, vs), a, uc)) == None{} : Maybe<&2, List<&2, Word(8n)>>}, {==}, _ => {==})
    case Fl.Val.nil{}:
      K.ff({Nt.Wd.label(Val.cell(v, a, uc)) == View.label(Fl.Val.view(v)) : Maybe<&2, List<&2, Word(8n)>>}, term)
    case Fl.Val.con{_, _}:
      K.ff({Nt.Wd.label(Val.cell(v, a, uc)) == View.label(Fl.Val.view(v)) : Maybe<&2, List<&2, Word(8n)>>}, term)

def word.count(v: Fl.Val, +a: Nat, +uc: Bool, term: K.Yes(Fl.Val.is_term(v))) -> {Nt.Wd.count(Val.cell(v, a, uc)) == View.count(Fl.Val.view(v)) : Nat}:
  match v:
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{+k, +vs}:
      By.nat(Fl.Val.length(vs), n => {Nt.Wd.count(Tree.cell(Re.tree.is_data(n, k, v, vs), a, uc)) == n : Nat}, {==}, _ => {==})
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(_)}:
      {==}
    case Fl.Val.u32{U32{_}}:
      {==}
    case Fl.Val.word{0n, _}:
      {==}
    case Fl.Val.word{1n+(_), WCon{_, _}}:
      {==}
    case Fl.Val.odd{_}:
      K.ff({Nt.Wd.count(Val.cell(v, a, uc)) == View.count(Fl.Val.view(v)) : Nat}, term)
    case Fl.Val.fun{+f, +vs}:
      By.nat(Fl.Val.length(vs), n2 => {Nt.Wd.count(Tree.cell(Re.tree.fun(n2, f, vs), a, uc)) == 0n : Nat}, {==}, _ => {==})
    case Fl.Val.exp{+f, +vs}:
      By.nat(Fl.Val.length(vs), n3 => {Nt.Wd.count(Tree.cell(Re.tree.exp(n3, f, vs), a, uc)) == 0n : Nat}, {==}, _ => {==})
    case Fl.Val.nil{}:
      K.ff({Nt.Wd.count(Val.cell(v, a, uc)) == View.count(Fl.Val.view(v)) : Nat}, term)
    case Fl.Val.con{_, _}:
      K.ff({Nt.Wd.count(Val.cell(v, a, uc)) == View.count(Fl.Val.view(v)) : Nat}, term)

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

def word.sort(+v: Fl.Val, +a: Ad, term: K.Yes(Fl.Val.is_term(v))) -> {Nt.Wd.sort(Val.word(v, a)) == Nt.Sort.value{} : Nt.Sort}:
  match v:
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{+k, +vs}:
      By.nat(Fl.Val.length(vs), n => {Nt.Wd.sort(Tree.word(Re.tree.is_data(n, k, v, vs), a)) == Nt.Sort.value{} : Nt.Sort}, {==}, +p => either(w => {Nt.Wd.sort(w) == Nt.Sort.value{} : Nt.Sort}, Te.if.is_data(v, k, p), a, ptr.ctor(k, p, v, a), {==}, b => s => j => u0 => {==}))
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(_)}:
      {==}
    case Fl.Val.u32{U32{_}}:
      {==}
    case Fl.Val.word{0n, _}:
      {==}
    case Fl.Val.word{1n+(_), WCon{_, _}}:
      {==}
    case Fl.Val.odd{_}:
      K.ff({Nt.Wd.sort(Val.word(v, a)) == Nt.Sort.value{} : Nt.Sort}, term)
    case Fl.Val.fun{+f, +vs}:
      By.nat(Fl.Val.length(vs), n2 => {Nt.Wd.sort(Tree.word(Re.tree.fun(n2, f, vs), a)) == Nt.Sort.value{} : Nt.Sort}, {==}, _ => {==})
    case Fl.Val.exp{+f, +vs}:
      By.nat(Fl.Val.length(vs), n3 => {Nt.Wd.sort(Tree.word(Re.tree.exp(n3, f, vs), a)) == Nt.Sort.value{} : Nt.Sort}, {==}, _ => {==})
    case Fl.Val.nil{}:
      K.ff({Nt.Wd.sort(Val.word(v, a)) == Nt.Sort.value{} : Nt.Sort}, term)
    case Fl.Val.con{_, _}:
      K.ff({Nt.Wd.sort(Val.word(v, a)) == Nt.Sort.value{} : Nt.Sort}, term)

def word.bit(+v: Fl.Val, +a: Ad, term: K.Yes(Fl.Val.is_term(v))) -> {Nt.Wd.bit(Val.word(v, a)) == Val.bit(v) : Maybe<&2, Bool>}:
  match v:
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{+k, +vs}:
      By.nat(Fl.Val.length(vs), n => {Nt.Wd.bit(Tree.word(Re.tree.is_data(n, k, v, vs), a)) == Bit.of(n, k) : Maybe<&2, Bool>}, {==}, +p => either(w => {Nt.Wd.bit(w) == Bit.of((1n+p), k) : Maybe<&2, Bool>}, Te.if.is_data(v, k, p), a, ptr.ctor(k, p, v, a), {==}, b => s => j => u0 => {==}))
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(_)}:
      {==}
    case Fl.Val.u32{U32{_}}:
      {==}
    case Fl.Val.word{0n, _}:
      {==}
    case Fl.Val.word{1n+(_), WCon{_, _}}:
      {==}
    case Fl.Val.odd{_}:
      K.ff({Nt.Wd.bit(Val.word(v, a)) == Val.bit(v) : Maybe<&2, Bool>}, term)
    case Fl.Val.fun{+f, +vs}:
      By.nat(Fl.Val.length(vs), n2 => {Nt.Wd.bit(Tree.word(Re.tree.fun(n2, f, vs), a)) == None{} : Maybe<&2, Bool>}, {==}, _ => {==})
    case Fl.Val.exp{+f, +vs}:
      By.nat(Fl.Val.length(vs), n3 => {Nt.Wd.bit(Tree.word(Re.tree.exp(n3, f, vs), a)) == None{} : Maybe<&2, Bool>}, {==}, _ => {==})
    case Fl.Val.nil{}:
      K.ff({Nt.Wd.bit(Val.word(v, a)) == Val.bit(v) : Maybe<&2, Bool>}, term)
    case Fl.Val.con{_, _}:
      K.ff({Nt.Wd.bit(Val.word(v, a)) == Val.bit(v) : Maybe<&2, Bool>}, term)

def test.ctor(v: Fl.Val, +j: List<&2, Word(8n)>, +a: Nat, +uc: Bool, term: K.Yes(Fl.Val.is_term(v))) -> {Nt.Test.run(Nt.Test.ctor{j}, Val.cell(v, a, uc), Nt.Wd.none{}) == Some{is.label(v, j)} : Maybe<&2, Bool>}:
  match v:
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{+k, +vs}:
      By.nat(Fl.Val.length(vs), n => {Nt.Test.run(Nt.Test.ctor{j}, Tree.cell(Re.tree.is_data(n, k, v, vs), a, uc), Nt.Wd.none{}) == Some{Sd.Name.is_eq(k, j)} : Maybe<&2, Bool>}, {==}, _ => {==})
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(_)}:
      {==}
    case Fl.Val.u32{U32{_}}:
      {==}
    case Fl.Val.word{0n, _}:
      {==}
    case Fl.Val.word{1n+(_), WCon{_, _}}:
      {==}
    case Fl.Val.odd{_}:
      K.ff({Nt.Test.run(Nt.Test.ctor{j}, Val.cell(v, a, uc), Nt.Wd.none{}) == Some{is.label(v, j)} : Maybe<&2, Bool>}, term)
    case Fl.Val.fun{+f, +vs}:
      By.nat(Fl.Val.length(vs), n2 => {Nt.Test.run(Nt.Test.ctor{j}, Tree.cell(Re.tree.fun(n2, f, vs), a, uc), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, {==}, _ => {==})
    case Fl.Val.exp{+f, +vs}:
      By.nat(Fl.Val.length(vs), n3 => {Nt.Test.run(Nt.Test.ctor{j}, Tree.cell(Re.tree.exp(n3, f, vs), a, uc), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, {==}, _ => {==})
    case Fl.Val.nil{}:
      K.ff({Nt.Test.run(Nt.Test.ctor{j}, Val.cell(v, a, uc), Nt.Wd.none{}) == Some{is.label(v, j)} : Maybe<&2, Bool>}, term)
    case Fl.Val.con{_, _}:
      K.ff({Nt.Test.run(Nt.Test.ctor{j}, Val.cell(v, a, uc), Nt.Wd.none{}) == Some{is.label(v, j)} : Maybe<&2, Bool>}, term)

def test.exact(v: Fl.Val, +j: List<&2, Word(8n)>, +m: Nat, +a: Nat, +uc: Bool, term: K.Yes(Fl.Val.is_term(v))) -> {Nt.Test.run(Nt.Test.exact{j, m}, Val.cell(v, a, uc), Nt.Wd.none{}) == Some{Bool.and(is.label(v, j), Nat.is_eq(m, View.count(Fl.Val.view(v))))} : Maybe<&2, Bool>}:
  match v:
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{+k, +vs}:
      By.nat(Fl.Val.length(vs), n => {Nt.Test.run(Nt.Test.exact{j, m}, Tree.cell(Re.tree.is_data(n, k, v, vs), a, uc), Nt.Wd.none{}) == Some{Bool.and(Sd.Name.is_eq(k, j), Nat.is_eq(m, n))} : Maybe<&2, Bool>}, {==}, _ => {==})
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(_)}:
      {==}
    case Fl.Val.u32{U32{_}}:
      {==}
    case Fl.Val.word{0n, _}:
      {==}
    case Fl.Val.word{1n+(_), WCon{_, _}}:
      {==}
    case Fl.Val.odd{_}:
      K.ff({Nt.Test.run(Nt.Test.exact{j, m}, Val.cell(v, a, uc), Nt.Wd.none{}) == Some{Bool.and(is.label(v, j), Nat.is_eq(m, View.count(Fl.Val.view(v))))} : Maybe<&2, Bool>}, term)
    case Fl.Val.fun{+f, +vs}:
      By.nat(Fl.Val.length(vs), n2 => {Nt.Test.run(Nt.Test.exact{j, m}, Tree.cell(Re.tree.fun(n2, f, vs), a, uc), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, {==}, _ => {==})
    case Fl.Val.exp{+f, +vs}:
      By.nat(Fl.Val.length(vs), n3 => {Nt.Test.run(Nt.Test.exact{j, m}, Tree.cell(Re.tree.exp(n3, f, vs), a, uc), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, {==}, _ => {==})
    case Fl.Val.nil{}:
      K.ff({Nt.Test.run(Nt.Test.exact{j, m}, Val.cell(v, a, uc), Nt.Wd.none{}) == Some{Bool.and(is.label(v, j), Nat.is_eq(m, View.count(Fl.Val.view(v))))} : Maybe<&2, Bool>}, term)
    case Fl.Val.con{_, _}:
      K.ff({Nt.Test.run(Nt.Test.exact{j, m}, Val.cell(v, a, uc), Nt.Wd.none{}) == Some{Bool.and(is.label(v, j), Nat.is_eq(m, View.count(Fl.Val.view(v))))} : Maybe<&2, Bool>}, term)

def test.count(v: Fl.Val, +j: List<&2, Word(8n)>, +m: Nat, +a: Nat, +uc: Bool, term: K.Yes(Fl.Val.is_term(v))) -> {Nt.Test.run(Nt.Test.count{j, m}, Val.cell(v, a, uc), Nt.Wd.none{}) == Nt.Test.count.if(is.label(v, j), m, View.count(Fl.Val.view(v))) : Maybe<&2, Bool>}:
  match v:
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{+k, +vs}:
      By.nat(Fl.Val.length(vs), n => {Nt.Test.run(Nt.Test.count{j, m}, Tree.cell(Re.tree.is_data(n, k, v, vs), a, uc), Nt.Wd.none{}) == Nt.Test.count.if(Sd.Name.is_eq(k, j), m, n) : Maybe<&2, Bool>}, {==}, _ => {==})
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(_)}:
      {==}
    case Fl.Val.u32{U32{_}}:
      {==}
    case Fl.Val.word{0n, _}:
      {==}
    case Fl.Val.word{1n+(_), WCon{_, _}}:
      {==}
    case Fl.Val.odd{_}:
      K.ff({Nt.Test.run(Nt.Test.count{j, m}, Val.cell(v, a, uc), Nt.Wd.none{}) == Nt.Test.count.if(is.label(v, j), m, View.count(Fl.Val.view(v))) : Maybe<&2, Bool>}, term)
    case Fl.Val.fun{+f, +vs}:
      By.nat(Fl.Val.length(vs), n2 => {Nt.Test.run(Nt.Test.count{j, m}, Tree.cell(Re.tree.fun(n2, f, vs), a, uc), Nt.Wd.none{}) == None{} : Maybe<&2, Bool>}, {==}, _ => {==})
    case Fl.Val.exp{+f, +vs}:
      By.nat(Fl.Val.length(vs), n3 => {Nt.Test.run(Nt.Test.count{j, m}, Tree.cell(Re.tree.exp(n3, f, vs), a, uc), Nt.Wd.none{}) == None{} : Maybe<&2, Bool>}, {==}, _ => {==})
    case Fl.Val.nil{}:
      K.ff({Nt.Test.run(Nt.Test.count{j, m}, Val.cell(v, a, uc), Nt.Wd.none{}) == Nt.Test.count.if(is.label(v, j), m, View.count(Fl.Val.view(v))) : Maybe<&2, Bool>}, term)
    case Fl.Val.con{_, _}:
      K.ff({Nt.Test.run(Nt.Test.count{j, m}, Val.cell(v, a, uc), Nt.Wd.none{}) == Nt.Test.count.if(is.label(v, j), m, View.count(Fl.Val.view(v))) : Maybe<&2, Bool>}, term)

# the word of a cell is Data when the cell is
def cell.data(t: Nt.Cell, +d: Bool, +p: Ad) -> {Nt.Wd.is_data(Cell.word(t, d, p)) == d : Bool}:
  match t:
    case Nt.Cell.ctor{+k, +n}:
      {\{False: _ => _ => {==}; \{True: \{Sl.Tree.none: _ => {==}; \{Sl.Tree.leaf: \{Ad: _ => _ => _ => \{True: _ => {==}; \{False: _ => {==}; \{}}}; \{}}; \{Sl.Tree.node: \{Ad: _ => _ => _ => \{True: _ => {==}; \{False: _ => {==}; \{}}}; \{}}; \{}}}}; \{}}} : @d2: Bool -> @t2: Sl.Tree -> @+p2: Ad -> {Nt.Wd.is_data(Ad.word(Sl.Tree.if(d2, t2), p2, Nt.Wd.ptr{t, d2, Ad.a(p2), Ad.u(p2)})) == d2 : Bool}}(d, Sl.Tree.of(k, n), p)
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
def fields.end(+vs: Fl.Val, +k: List<&2, Word(8n)>, +a: Ad, +good: K.Yes(Re.is_good.fields(vs))) -> {Nt.Wd.is_data(Tree.word(Re.Ctor.tree(Fl.Val.length(vs), k, Fl.Val.is_data(Fl.Val.ctor{k, vs}), Re.Val.tree(vs, True{})), a)) == Fl.Val.is_data(Fl.Val.ctor{k, vs}) : Bool}:
  Gl.cases(vs => {Nt.Wd.is_data(Tree.word(Re.Ctor.tree(Fl.Val.length(vs), k, Fl.Val.is_data(Fl.Val.ctor{k, vs}), Re.Val.tree(vs, True{})), a)) == Fl.Val.is_data(Fl.Val.ctor{k, vs}) : Bool}, {==}, +x => +z => _ => cell.data(Nt.Cell.ctor{k, Fl.Val.length(Fl.Val.con{x, z})}, Fl.Val.is_data(Fl.Val.ctor{k, Fl.Val.con{x, z}}), a), vs, good)

def held.data(n: Nat, +w: Nt.Wd, +t: Nt.Cell, +f: Nt.Fn, +xs: Gc.Tree, +a: Ad, e: K.No(Nt.Wd.is_data(w))) -> K.No(Nt.Wd.is_data(Tree.word(Re.Held.tree(n, w, t, f, xs), a))):
  match n:
    case 0n:
      e
    case 1n+_:
      cell.data(t, False{}, a)

# a word says whether its value is Data
def word.data(v: Fl.Val, +a: Ad, term: K.Yes(Fl.Val.is_term(v)), +good: K.Yes(Re.is_good.value(v))) -> {Nt.Wd.is_data(Val.word(v, a)) == Fl.Val.is_data(v) : Bool}:
  match v:
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{+k, +vs}:
      fields.end(vs, k, a, K.and.r(Te.is_lt.of2(vs), Re.is_good.fields(vs), good))
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(_)}:
      {==}
    case Fl.Val.u32{U32{_}}:
      {==}
    case Fl.Val.word{0n, _}:
      {==}
    case Fl.Val.word{1n+(_), WCon{_, _}}:
      {==}
    case Fl.Val.odd{_}:
      K.ff({Nt.Wd.is_data(Val.word(v, a)) == Fl.Val.is_data(v) : Bool}, term)
    case Fl.Val.fun{+f, +vs}:
      held.data(Fl.Val.length(vs), Nt.Wd.fun{f}, Nt.Cell.fun{}, f, Re.Val.tree(vs, True{}), a, {==})
    case Fl.Val.exp{+f, +vs}:
      held.data(Fl.Val.length(vs), Nt.Wd.exp{f}, Nt.Cell.exp{}, f, Re.Val.tree(vs, True{}), a, {==})
    case Fl.Val.nil{}:
      K.ff({Nt.Wd.is_data(Val.word(v, a)) == Fl.Val.is_data(v) : Bool}, term)
    case Fl.Val.con{_, _}:
      K.ff({Nt.Wd.is_data(Val.word(v, a)) == Fl.Val.is_data(v) : Bool}, term)

def fields.data(+vs: Fl.Val, +k: List<&2, Word(8n)>, +a: Ad, +good: K.Yes(Re.is_good.fields(vs))) -> {Nt.Test.run(Nt.Test.data{}, Tree.word(Re.Ctor.tree(Fl.Val.length(vs), k, Fl.Val.is_data(Fl.Val.ctor{k, vs}), Re.Val.tree(vs, True{})), a), Nt.Wd.none{}) == Some{Fl.Val.is_data(Fl.Val.ctor{k, vs})} : Maybe<&2, Bool>}:
  Gl.cases(vs => {Nt.Test.run(Nt.Test.data{}, Tree.word(Re.Ctor.tree(Fl.Val.length(vs), k, Fl.Val.is_data(Fl.Val.ctor{k, vs}), Re.Val.tree(vs, True{})), a), Nt.Wd.none{}) == Some{Fl.Val.is_data(Fl.Val.ctor{k, vs})} : Maybe<&2, Bool>}, {==}, +x => +z => _ => (+t1 = Fl.Val.is_data(Fl.Val.ctor{k, Fl.Val.con{x, z}}); {\{Nt.Cell.ctor: +k2 => +n => {\{False: _ => _ => {==}; \{True: \{Sl.Tree.none: _ => {==}; \{Sl.Tree.leaf: \{Ad: _ => _ => _ => \{True: _ => {==}; \{False: _ => {==}; \{}}}; \{}}; \{Sl.Tree.node: \{Ad: _ => _ => _ => \{True: _ => {==}; \{False: _ => {==}; \{}}}; \{}}; \{}}}}; \{}}} : @d2: Bool -> @t2: Sl.Tree -> @+p2: Ad -> {Nt.Test.run(Nt.Test.data{}, Ad.word(Sl.Tree.if(d2, t2), p2, Nt.Wd.ptr{Nt.Cell.ctor{k2, n}, d2, Ad.a(p2), Ad.u(p2)}), Nt.Wd.none{}) == Some{d2} : Maybe<&2, Bool>}}(t1, Sl.Tree.of(k2, n), a); \{Nt.Cell.pair: _ => {==}; \{Nt.Cell.con: {==}; \{Nt.Cell.fun: {==}; \{Nt.Cell.exp: {==}; \{Nt.Cell.frame: {==}; \{}}}}}}} : @t3: Nt.Cell -> {Nt.Test.run(Nt.Test.data{}, Cell.word(t3, t1, a), Nt.Wd.none{}) == Some{t1} : Maybe<&2, Bool>}}(Nt.Cell.ctor{k, Fl.Val.length(Fl.Val.con{x, z})})), vs, good)

def test.data(v: Fl.Val, +a: Ad, term: K.Yes(Fl.Val.is_term(v)), +good: K.Yes(Re.is_good.value(v))) -> {run.data(v, a) == Some{Fl.Val.is_data(v)} : Maybe<&2, Bool>}:
  match v:
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{+k, +vs}:
      fields.data(vs, k, a, K.and.r(Te.is_lt.of2(vs), Re.is_good.fields(vs), good))
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(_)}:
      {==}
    case Fl.Val.u32{U32{_}}:
      {==}
    case Fl.Val.word{0n, _}:
      {==}
    case Fl.Val.word{1n+(_), WCon{_, _}}:
      {==}
    case Fl.Val.odd{_}:
      K.ff({run.data(v, a) == Some{Fl.Val.is_data(v)} : Maybe<&2, Bool>}, term)
    case Fl.Val.fun{+f, +vs}:
      By.nat(Fl.Val.length(vs), n => {Nt.Test.run(Nt.Test.data{}, Tree.word(Re.tree.fun(n, f, vs), a), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, {==}, _ => {==})
    case Fl.Val.exp{+f, +vs}:
      By.nat(Fl.Val.length(vs), n2 => {Nt.Test.run(Nt.Test.data{}, Tree.word(Re.tree.exp(n2, f, vs), a), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, {==}, _ => {==})
    case Fl.Val.nil{}:
      K.ff({run.data(v, a) == Some{Fl.Val.is_data(v)} : Maybe<&2, Bool>}, term)
    case Fl.Val.con{_, _}:
      K.ff({run.data(v, a) == Some{Fl.Val.is_data(v)} : Maybe<&2, Bool>}, term)
