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

type WordOk<w: Nt.Wd, v: Fl.Val, bit: Maybe<&2, Bool>, y: Nt.Wd, j: List<&2, Word(8n)>> is Data:
  WordOk{
    s: {Nt.Wd.sort(w) == Nt.Sort.value{} : Nt.Sort},
    e: {Nt.Test.run(Nt.Test.exp{}, w, y) == Some{Is.exp(v)} : Maybe<&2, Bool>},
    f: {Nt.Test.run(Nt.Test.fun{}, w, y) == Some{Is.fun(v)} : Maybe<&2, Bool>},
    r: {Nt.Test.run(Nt.Test.rfl{}, w, y) == Some{Is.rfl(v)} : Maybe<&2, Bool>},
    l: {Nt.Test.run(Nt.Test.is_lab{}, w, y) == Some{Is.label(v)} : Maybe<&2, Bool>},
    b: {Nt.Test.run(Nt.Test.lab{j}, w, y) == Some{Is.lab(v, j)} : Maybe<&2, Bool>},
    m: {Nt.Test.run(Nt.Test.small{}, w, y) == Some{Is.small(v)} : Maybe<&2, Bool>},
    p: {Nt.Test.run(Nt.Test.is_pair{}, w, y) == Some{Ss.Is.pair(v)} : Maybe<&2, Bool>},
    c: {Nt.Test.run(Nt.Test.is_ctor{}, w, y) == Some{Is.ctor(v)} : Maybe<&2, Bool>},
    o: {Nt.Test.run(Nt.Test.none{}, w, y) == Some{False{}} : Maybe<&2, Bool>},
    n: {Nt.Test.run(Nt.Test.nil{}, w, y) == Some{False{}} : Maybe<&2, Bool>},
    k: {Nt.Test.run(Nt.Test.con{}, w, y) == Some{False{}} : Maybe<&2, Bool>},
    u: {Nt.Wd.number(w) == Fl.Val.number(v) : Maybe<&2, Nt.Number>},
    t: {Nt.Wd.bit(w) == bit : Maybe<&2, Bool>}
  }

def word.ok.ctor(n: Nat, +k: List<&2, Word(8n)>, +vs: Fl.Val, +d: Bool, +xs: Gc.Tree, +a: Ad, +y: Nt.Wd, +j: List<&2, Word(8n)>) ->
  WordOk<Tree.word(Re.Ctor.tree(n, k, d, xs), a), Fl.Val.ctor{k, vs}, Bit.of(n, k), y, j>:
  match n:
    case 0n:
      WordOk{{==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}}
    case 1n+(+p):
      either(w => WordOk<w, Fl.Val.ctor{k, vs}, Bit.of(1n+p, k), y, j>, Sl.Tree.if(d, Sl.Tree.of(k, 1n+p)), a, Nt.Wd.ptr{Nt.Cell.ctor{k, 1n+p}, d, Ad.a(a), Ad.u(a)},
        WordOk{{==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}},
        +b => +s => +i => +u0 => WordOk{{==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}})

def word.ok.fun(n: Nat, +f: Nt.Fn, +vs: Fl.Val, +xs: Gc.Tree, +a: Ad, +y: Nt.Wd, +j: List<&2, Word(8n)>) ->
  WordOk<Tree.word(Re.Held.tree(n, Nt.Wd.fun{f}, Nt.Cell.fun{}, f, xs), a), Fl.Val.fun{f, vs}, None{}, y, j>:
  match n:
    case 0n:
      WordOk{{==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}}
    case 1n+_:
      WordOk{{==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}}

def word.ok.exp(n: Nat, +f: Nt.Fn, +vs: Fl.Val, +xs: Gc.Tree, +a: Ad, +y: Nt.Wd, +j: List<&2, Word(8n)>) ->
  WordOk<Tree.word(Re.Held.tree(n, Nt.Wd.exp{f}, Nt.Cell.exp{}, f, xs), a), Fl.Val.exp{f, vs}, None{}, y, j>:
  match n:
    case 0n:
      WordOk{{==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}}
    case 1n+_:
      WordOk{{==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}}

def word.ok(v: Fl.Val, +a: Ad, +y: Nt.Wd, +j: List<&2, Word(8n)>, term: Ss.T(Fl.Val.is_term(v))) -> WordOk<Val.word(v, a), v, Val.bit(v), y, j>:
  match v:
    case Fl.Val.lab{+k}:
      WordOk{{==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}}
    case Fl.Val.rfl{}:
      WordOk{{==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}}
    case Fl.Val.opq{}:
      WordOk{{==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}}
    case Fl.Val.tup{+q, +x, +z}:
      WordOk{{==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}}
    case Fl.Val.ctor{+k, +vs}:
      word.ok.ctor(Fl.Val.length(vs), k, vs, Fl.Val.is_data(Fl.Val.ctor{k, vs}), Re.Val.tree(vs, True{}), a, y, j)
    case Fl.Val.nat{0n}:
      WordOk{{==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}}
    case Fl.Val.nat{1n+(+n)}:
      WordOk{{==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}}
    case Fl.Val.u32{U32{+u}}:
      WordOk{{==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}}
    case Fl.Val.word{0n, +w}:
      WordOk{{==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}}
    case Fl.Val.word{1n+(+n), WCon{+b, +t}}:
      WordOk{{==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}}
    case Fl.Val.odd{+k}:
      K.ff(WordOk<Val.word(Fl.Val.odd{k}, a), Fl.Val.odd{k}, Val.bit(Fl.Val.odd{k}), y, j>, term)
    case Fl.Val.fun{+f, +vs}:
      word.ok.fun(Fl.Val.length(vs), f, vs, Re.Val.tree(vs, True{}), a, y, j)
    case Fl.Val.exp{+f, +vs}:
      word.ok.exp(Fl.Val.length(vs), f, vs, Re.Val.tree(vs, True{}), a, y, j)
    case Fl.Val.nil{}:
      K.ff(WordOk<Val.word(Fl.Val.nil{}, a), Fl.Val.nil{}, Val.bit(Fl.Val.nil{}), y, j>, term)
    case Fl.Val.con{+x, +z}:
      K.ff(WordOk<Val.word(Fl.Val.con{x, z}, a), Fl.Val.con{x, z}, Val.bit(Fl.Val.con{x, z}), y, j>, term)

def word.elim(-R: Data, -w: Nt.Wd, -v: Fl.Val, -bit: Maybe<&2, Bool>, -y: Nt.Wd, -j: List<&2, Word(8n)>, ok: WordOk<w, v, bit, y, j>,
  go: @+_: {Nt.Wd.sort(w) == Nt.Sort.value{} : Nt.Sort} ->
      @+_: {Nt.Test.run(Nt.Test.exp{}, w, y) == Some{Is.exp(v)} : Maybe<&2, Bool>} ->
      @+_: {Nt.Test.run(Nt.Test.fun{}, w, y) == Some{Is.fun(v)} : Maybe<&2, Bool>} ->
      @+_: {Nt.Test.run(Nt.Test.rfl{}, w, y) == Some{Is.rfl(v)} : Maybe<&2, Bool>} ->
      @+_: {Nt.Test.run(Nt.Test.is_lab{}, w, y) == Some{Is.label(v)} : Maybe<&2, Bool>} ->
      @+_: {Nt.Test.run(Nt.Test.lab{j}, w, y) == Some{Is.lab(v, j)} : Maybe<&2, Bool>} ->
      @+_: {Nt.Test.run(Nt.Test.small{}, w, y) == Some{Is.small(v)} : Maybe<&2, Bool>} ->
      @+_: {Nt.Test.run(Nt.Test.is_pair{}, w, y) == Some{Ss.Is.pair(v)} : Maybe<&2, Bool>} ->
      @+_: {Nt.Test.run(Nt.Test.is_ctor{}, w, y) == Some{Is.ctor(v)} : Maybe<&2, Bool>} ->
      @+_: {Nt.Test.run(Nt.Test.none{}, w, y) == Some{False{}} : Maybe<&2, Bool>} ->
      @+_: {Nt.Test.run(Nt.Test.nil{}, w, y) == Some{False{}} : Maybe<&2, Bool>} ->
      @+_: {Nt.Test.run(Nt.Test.con{}, w, y) == Some{False{}} : Maybe<&2, Bool>} ->
      @+_: {Nt.Wd.number(w) == Fl.Val.number(v) : Maybe<&2, Nt.Number>} ->
      @+_: {Nt.Wd.bit(w) == bit : Maybe<&2, Bool>} -> R) -> R:
  match ok:
    case WordOk{+s, +e, +f, +r, +l, +b, +m, +p, +c, +o, +n, +k, +u, +t}:
      go(s, e, f, r, l, b, m, p, c, o, n, k, u, t)

def word.use(-R: Data, +v: Fl.Val, +a: Ad, +y: Nt.Wd, +j: List<&2, Word(8n)>, term: Ss.T(Fl.Val.is_term(v)),
  go: @+_: {Nt.Wd.sort(Val.word(v, a)) == Nt.Sort.value{} : Nt.Sort} ->
      @+_: {Nt.Test.run(Nt.Test.exp{}, Val.word(v, a), y) == Some{Is.exp(v)} : Maybe<&2, Bool>} ->
      @+_: {Nt.Test.run(Nt.Test.fun{}, Val.word(v, a), y) == Some{Is.fun(v)} : Maybe<&2, Bool>} ->
      @+_: {Nt.Test.run(Nt.Test.rfl{}, Val.word(v, a), y) == Some{Is.rfl(v)} : Maybe<&2, Bool>} ->
      @+_: {Nt.Test.run(Nt.Test.is_lab{}, Val.word(v, a), y) == Some{Is.label(v)} : Maybe<&2, Bool>} ->
      @+_: {Nt.Test.run(Nt.Test.lab{j}, Val.word(v, a), y) == Some{Is.lab(v, j)} : Maybe<&2, Bool>} ->
      @+_: {Nt.Test.run(Nt.Test.small{}, Val.word(v, a), y) == Some{Is.small(v)} : Maybe<&2, Bool>} ->
      @+_: {Nt.Test.run(Nt.Test.is_pair{}, Val.word(v, a), y) == Some{Ss.Is.pair(v)} : Maybe<&2, Bool>} ->
      @+_: {Nt.Test.run(Nt.Test.is_ctor{}, Val.word(v, a), y) == Some{Is.ctor(v)} : Maybe<&2, Bool>} ->
      @+_: {Nt.Test.run(Nt.Test.none{}, Val.word(v, a), y) == Some{False{}} : Maybe<&2, Bool>} ->
      @+_: {Nt.Test.run(Nt.Test.nil{}, Val.word(v, a), y) == Some{False{}} : Maybe<&2, Bool>} ->
      @+_: {Nt.Test.run(Nt.Test.con{}, Val.word(v, a), y) == Some{False{}} : Maybe<&2, Bool>} ->
      @+_: {Nt.Wd.number(Val.word(v, a)) == Fl.Val.number(v) : Maybe<&2, Nt.Number>} ->
      @+_: {Nt.Wd.bit(Val.word(v, a)) == Val.bit(v) : Maybe<&2, Bool>} -> R) -> R:
  word.elim(R, Val.word(v, a), v, Val.bit(v), y, j, word.ok(v, a, y, j, term), go)

def word.sort(v: Fl.Val, +a: Ad, term: Ss.T(Fl.Val.is_term(v))) -> {Nt.Wd.sort(Val.word(v, a)) == Nt.Sort.value{} : Nt.Sort}:
  word.use({Nt.Wd.sort(Val.word(v, a)) == Nt.Sort.value{} : Nt.Sort}, v, a, Nt.Wd.none{}, Nil{}, term, +e => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => e)

def test.exp(v: Fl.Val, +a: Ad, +y: Nt.Wd, term: Ss.T(Fl.Val.is_term(v))) -> {Nt.Test.run(Nt.Test.exp{}, Val.word(v, a), y) == Some{Is.exp(v)} : Maybe<&2, Bool>}:
  word.use({Nt.Test.run(Nt.Test.exp{}, Val.word(v, a), y) == Some{Is.exp(v)} : Maybe<&2, Bool>}, v, a, y, Nil{}, term, +_ => +e => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => e)

def test.fun(v: Fl.Val, +a: Ad, +y: Nt.Wd, term: Ss.T(Fl.Val.is_term(v))) -> {Nt.Test.run(Nt.Test.fun{}, Val.word(v, a), y) == Some{Is.fun(v)} : Maybe<&2, Bool>}:
  word.use({Nt.Test.run(Nt.Test.fun{}, Val.word(v, a), y) == Some{Is.fun(v)} : Maybe<&2, Bool>}, v, a, y, Nil{}, term, +_ => +_ => +e => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => e)

def test.rfl(v: Fl.Val, +a: Ad, +y: Nt.Wd, term: Ss.T(Fl.Val.is_term(v))) -> {Nt.Test.run(Nt.Test.rfl{}, Val.word(v, a), y) == Some{Is.rfl(v)} : Maybe<&2, Bool>}:
  word.use({Nt.Test.run(Nt.Test.rfl{}, Val.word(v, a), y) == Some{Is.rfl(v)} : Maybe<&2, Bool>}, v, a, y, Nil{}, term, +_ => +_ => +_ => +e => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => e)

def test.label(v: Fl.Val, +a: Ad, +y: Nt.Wd, term: Ss.T(Fl.Val.is_term(v))) -> {Nt.Test.run(Nt.Test.is_lab{}, Val.word(v, a), y) == Some{Is.label(v)} : Maybe<&2, Bool>}:
  word.use({Nt.Test.run(Nt.Test.is_lab{}, Val.word(v, a), y) == Some{Is.label(v)} : Maybe<&2, Bool>}, v, a, y, Nil{}, term, +_ => +_ => +_ => +_ => +e => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => e)

def test.lab(v: Fl.Val, +j: List<&2, Word(8n)>, +a: Ad, +y: Nt.Wd, term: Ss.T(Fl.Val.is_term(v))) -> {Nt.Test.run(Nt.Test.lab{j}, Val.word(v, a), y) == Some{Is.lab(v, j)} : Maybe<&2, Bool>}:
  word.use({Nt.Test.run(Nt.Test.lab{j}, Val.word(v, a), y) == Some{Is.lab(v, j)} : Maybe<&2, Bool>}, v, a, y, j, term, +_ => +_ => +_ => +_ => +_ => +e => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => e)

def test.small(v: Fl.Val, +a: Ad, +y: Nt.Wd, term: Ss.T(Fl.Val.is_term(v))) -> {Nt.Test.run(Nt.Test.small{}, Val.word(v, a), y) == Some{Is.small(v)} : Maybe<&2, Bool>}:
  word.use({Nt.Test.run(Nt.Test.small{}, Val.word(v, a), y) == Some{Is.small(v)} : Maybe<&2, Bool>}, v, a, y, Nil{}, term, +_ => +_ => +_ => +_ => +_ => +_ => +e => +_ => +_ => +_ => +_ => +_ => +_ => +_ => e)

def test.pair(v: Fl.Val, +a: Ad, +y: Nt.Wd, term: Ss.T(Fl.Val.is_term(v))) -> {Nt.Test.run(Nt.Test.is_pair{}, Val.word(v, a), y) == Some{Ss.Is.pair(v)} : Maybe<&2, Bool>}:
  word.use({Nt.Test.run(Nt.Test.is_pair{}, Val.word(v, a), y) == Some{Ss.Is.pair(v)} : Maybe<&2, Bool>}, v, a, y, Nil{}, term, +_ => +_ => +_ => +_ => +_ => +_ => +_ => +e => +_ => +_ => +_ => +_ => +_ => +_ => e)

def test.is_ctor(v: Fl.Val, +a: Ad, +y: Nt.Wd, term: Ss.T(Fl.Val.is_term(v))) -> {Nt.Test.run(Nt.Test.is_ctor{}, Val.word(v, a), y) == Some{Is.ctor(v)} : Maybe<&2, Bool>}:
  word.use({Nt.Test.run(Nt.Test.is_ctor{}, Val.word(v, a), y) == Some{Is.ctor(v)} : Maybe<&2, Bool>}, v, a, y, Nil{}, term, +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +e => +_ => +_ => +_ => +_ => +_ => e)

def test.none(v: Fl.Val, +a: Ad, +y: Nt.Wd, term: Ss.T(Fl.Val.is_term(v))) -> {Nt.Test.run(Nt.Test.none{}, Val.word(v, a), y) == Some{False{}} : Maybe<&2, Bool>}:
  word.use({Nt.Test.run(Nt.Test.none{}, Val.word(v, a), y) == Some{False{}} : Maybe<&2, Bool>}, v, a, y, Nil{}, term, +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +e => +_ => +_ => +_ => +_ => e)

def test.nil(v: Fl.Val, +a: Ad, +y: Nt.Wd, term: Ss.T(Fl.Val.is_term(v))) -> {Nt.Test.run(Nt.Test.nil{}, Val.word(v, a), y) == Some{False{}} : Maybe<&2, Bool>}:
  word.use({Nt.Test.run(Nt.Test.nil{}, Val.word(v, a), y) == Some{False{}} : Maybe<&2, Bool>}, v, a, y, Nil{}, term, +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +e => +_ => +_ => +_ => e)

def test.con(v: Fl.Val, +a: Ad, +y: Nt.Wd, term: Ss.T(Fl.Val.is_term(v))) -> {Nt.Test.run(Nt.Test.con{}, Val.word(v, a), y) == Some{False{}} : Maybe<&2, Bool>}:
  word.use({Nt.Test.run(Nt.Test.con{}, Val.word(v, a), y) == Some{False{}} : Maybe<&2, Bool>}, v, a, y, Nil{}, term, +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +e => +_ => +_ => e)

def word.number(v: Fl.Val, +a: Ad, term: Ss.T(Fl.Val.is_term(v))) -> {Nt.Wd.number(Val.word(v, a)) == Fl.Val.number(v) : Maybe<&2, Nt.Number>}:
  word.use({Nt.Wd.number(Val.word(v, a)) == Fl.Val.number(v) : Maybe<&2, Nt.Number>}, v, a, Nt.Wd.none{}, Nil{}, term, +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +e => +_ => e)

def word.bit(v: Fl.Val, +a: Ad, term: Ss.T(Fl.Val.is_term(v))) -> {Nt.Wd.bit(Val.word(v, a)) == Val.bit(v) : Maybe<&2, Bool>}:
  word.use({Nt.Wd.bit(Val.word(v, a)) == Val.bit(v) : Maybe<&2, Bool>}, v, a, Nt.Wd.none{}, Nil{}, term, +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +e => e)

def test.num(v: Fl.Val, +t0: Nt.Num, +a: Ad, +y: Nt.Wd, term: Ss.T(Fl.Val.is_term(v))) -> {Nt.Test.run(Nt.Test.num{t0}, Val.word(v, a), y) == Some{Fl.Val.is_num(t0, v)} : Maybe<&2, Bool>}:
  word.use({Nt.Test.run(Nt.Test.num{t0}, Val.word(v, a), y) == Some{Fl.Val.is_num(t0, v)} : Maybe<&2, Bool>}, v, a, y, Nil{}, term,
    +s => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +u => +_ =>
    %Equal.sym(Nt.Sort, Nt.Wd.sort(Val.word(v, a)), Nt.Sort.value{}, s) : {Nt.Test.run.if(Nt.Test.is_ok(Nt.Test.num{t0}, _), Some{Nt.Number.has(Nt.Wd.number(Val.word(v, a)), t0)}) == Some{Fl.Val.is_num(t0, v)} : Maybe<&2, Bool>}
    %Equal.sym(Maybe<&2, Nt.Number>, Nt.Wd.number(Val.word(v, a)), Fl.Val.number(v), u) : {Some{Nt.Number.has(_, t0)} == Some{Fl.Val.is_num(t0, v)} : Maybe<&2, Bool>}
    {==})

# Numbers and constructors
# ------------------------

type CellOk<w: Nt.Wd, lbl: Maybe<&2, List<&2, Word(8n)>>, cnt: Nat, j: List<&2, Word(8n)>, m: Nat> is Data:
  CellOk{
    l: {Nt.Wd.label(w) == lbl : Maybe<&2, List<&2, Word(8n)>>},
    n: {Nt.Wd.count(w) == cnt : Nat},
    c: {Nt.Test.run(Nt.Test.ctor{j}, w, Nt.Wd.none{}) == Some{Nt.Label.is(lbl, j)} : Maybe<&2, Bool>},
    x: {Nt.Test.run(Nt.Test.exact{j, m}, w, Nt.Wd.none{}) == Some{Bool.and(Nt.Label.is(lbl, j), Nat.is_eq(m, cnt))} : Maybe<&2, Bool>},
    k: {Nt.Test.run(Nt.Test.count{j, m}, w, Nt.Wd.none{}) == Nt.Test.count.if(Nt.Label.is(lbl, j), m, cnt) : Maybe<&2, Bool>}
  }

def cell.ok.ctor(n: Nat, +k: List<&2, Word(8n)>, +d: Bool, +xs: Gc.Tree, +a: Nat, +uc: Bool, +j: List<&2, Word(8n)>, +m: Nat) ->
  CellOk<Tree.cell(Re.Ctor.tree(n, k, d, xs), a, uc), Some{k}, n, j, m>:
  match n:
    case 0n:
      CellOk{{==}, {==}, {==}, {==}, {==}}
    case 1n+_:
      CellOk{{==}, {==}, {==}, {==}, {==}}

def cell.ok.fun(n: Nat, +f: Nt.Fn, +xs: Gc.Tree, +a: Nat, +uc: Bool, +j: List<&2, Word(8n)>, +m: Nat) ->
  CellOk<Tree.cell(Re.Held.tree(n, Nt.Wd.fun{f}, Nt.Cell.fun{}, f, xs), a, uc), None{}, 0n, j, m>:
  match n:
    case 0n:
      CellOk{{==}, {==}, {==}, {==}, {==}}
    case 1n+_:
      CellOk{{==}, {==}, {==}, {==}, {==}}

def cell.ok.exp(n: Nat, +f: Nt.Fn, +xs: Gc.Tree, +a: Nat, +uc: Bool, +j: List<&2, Word(8n)>, +m: Nat) ->
  CellOk<Tree.cell(Re.Held.tree(n, Nt.Wd.exp{f}, Nt.Cell.exp{}, f, xs), a, uc), None{}, 0n, j, m>:
  match n:
    case 0n:
      CellOk{{==}, {==}, {==}, {==}, {==}}
    case 1n+_:
      CellOk{{==}, {==}, {==}, {==}, {==}}

def cell.ok(v: Fl.Val, +a: Nat, +uc: Bool, +j: List<&2, Word(8n)>, +m: Nat, term: Ss.T(Fl.Val.is_term(v))) ->
  CellOk<Val.cell(v, a, uc), View.label(Fl.Val.view(v)), View.count(Fl.Val.view(v)), j, m>:
  match v:
    case Fl.Val.lab{+k}:
      CellOk{{==}, {==}, {==}, {==}, {==}}
    case Fl.Val.rfl{}:
      CellOk{{==}, {==}, {==}, {==}, {==}}
    case Fl.Val.opq{}:
      CellOk{{==}, {==}, {==}, {==}, {==}}
    case Fl.Val.tup{+q, +x, +z}:
      CellOk{{==}, {==}, {==}, {==}, {==}}
    case Fl.Val.ctor{+k, +vs}:
      cell.ok.ctor(Fl.Val.length(vs), k, Fl.Val.is_data(Fl.Val.ctor{k, vs}), Re.Val.tree(vs, True{}), a, uc, j, m)
    case Fl.Val.nat{0n}:
      CellOk{{==}, {==}, {==}, {==}, {==}}
    case Fl.Val.nat{1n+(+n)}:
      CellOk{{==}, {==}, {==}, {==}, {==}}
    case Fl.Val.u32{U32{+u}}:
      CellOk{{==}, {==}, {==}, {==}, {==}}
    case Fl.Val.word{0n, +w}:
      CellOk{{==}, {==}, {==}, {==}, {==}}
    case Fl.Val.word{1n+(+n), WCon{+b, +t}}:
      CellOk{{==}, {==}, {==}, {==}, {==}}
    case Fl.Val.odd{+k}:
      K.ff(CellOk<Val.cell(Fl.Val.odd{k}, a, uc), View.label(Fl.Val.view(Fl.Val.odd{k})), View.count(Fl.Val.view(Fl.Val.odd{k})), j, m>, term)
    case Fl.Val.fun{+f, +vs}:
      cell.ok.fun(Fl.Val.length(vs), f, Re.Val.tree(vs, True{}), a, uc, j, m)
    case Fl.Val.exp{+f, +vs}:
      cell.ok.exp(Fl.Val.length(vs), f, Re.Val.tree(vs, True{}), a, uc, j, m)
    case Fl.Val.nil{}:
      K.ff(CellOk<Val.cell(Fl.Val.nil{}, a, uc), View.label(Fl.Val.view(Fl.Val.nil{})), View.count(Fl.Val.view(Fl.Val.nil{})), j, m>, term)
    case Fl.Val.con{+x, +z}:
      K.ff(CellOk<Val.cell(Fl.Val.con{x, z}, a, uc), View.label(Fl.Val.view(Fl.Val.con{x, z})), View.count(Fl.Val.view(Fl.Val.con{x, z})), j, m>, term)

def cell.elim(-R: Data, -w: Nt.Wd, -lbl: Maybe<&2, List<&2, Word(8n)>>, -cnt: Nat, -j: List<&2, Word(8n)>, -m: Nat, ok: CellOk<w, lbl, cnt, j, m>,
  go: @+_: {Nt.Wd.label(w) == lbl : Maybe<&2, List<&2, Word(8n)>>} ->
      @+_: {Nt.Wd.count(w) == cnt : Nat} ->
      @+_: {Nt.Test.run(Nt.Test.ctor{j}, w, Nt.Wd.none{}) == Some{Nt.Label.is(lbl, j)} : Maybe<&2, Bool>} ->
      @+_: {Nt.Test.run(Nt.Test.exact{j, m}, w, Nt.Wd.none{}) == Some{Bool.and(Nt.Label.is(lbl, j), Nat.is_eq(m, cnt))} : Maybe<&2, Bool>} ->
      @+_: {Nt.Test.run(Nt.Test.count{j, m}, w, Nt.Wd.none{}) == Nt.Test.count.if(Nt.Label.is(lbl, j), m, cnt) : Maybe<&2, Bool>} -> R) -> R:
  match ok:
    case CellOk{+l, +n, +c, +x, +k}:
      go(l, n, c, x, k)

def cell.use(-R: Data, +v: Fl.Val, +a: Nat, +uc: Bool, +j: List<&2, Word(8n)>, +m: Nat, term: Ss.T(Fl.Val.is_term(v)),
  go: @+_: {Nt.Wd.label(Val.cell(v, a, uc)) == View.label(Fl.Val.view(v)) : Maybe<&2, List<&2, Word(8n)>>} ->
      @+_: {Nt.Wd.count(Val.cell(v, a, uc)) == View.count(Fl.Val.view(v)) : Nat} ->
      @+_: {Nt.Test.run(Nt.Test.ctor{j}, Val.cell(v, a, uc), Nt.Wd.none{}) == Some{Nt.Label.is(View.label(Fl.Val.view(v)), j)} : Maybe<&2, Bool>} ->
      @+_: {Nt.Test.run(Nt.Test.exact{j, m}, Val.cell(v, a, uc), Nt.Wd.none{}) == Some{Bool.and(Nt.Label.is(View.label(Fl.Val.view(v)), j), Nat.is_eq(m, View.count(Fl.Val.view(v))))} : Maybe<&2, Bool>} ->
      @+_: {Nt.Test.run(Nt.Test.count{j, m}, Val.cell(v, a, uc), Nt.Wd.none{}) == Nt.Test.count.if(Nt.Label.is(View.label(Fl.Val.view(v)), j), m, View.count(Fl.Val.view(v))) : Maybe<&2, Bool>} -> R) -> R:
  cell.elim(R, Val.cell(v, a, uc), View.label(Fl.Val.view(v)), View.count(Fl.Val.view(v)), j, m, cell.ok(v, a, uc, j, m, term), go)

def word.label(v: Fl.Val, +a: Nat, +uc: Bool, term: Ss.T(Fl.Val.is_term(v))) -> {Nt.Wd.label(Val.cell(v, a, uc)) == View.label(Fl.Val.view(v)) : Maybe<&2, List<&2, Word(8n)>>}:
  cell.use({Nt.Wd.label(Val.cell(v, a, uc)) == View.label(Fl.Val.view(v)) : Maybe<&2, List<&2, Word(8n)>>}, v, a, uc, Nil{}, 0n, term, +e => +_ => +_ => +_ => +_ => e)

def word.count(v: Fl.Val, +a: Nat, +uc: Bool, term: Ss.T(Fl.Val.is_term(v))) -> {Nt.Wd.count(Val.cell(v, a, uc)) == View.count(Fl.Val.view(v)) : Nat}:
  cell.use({Nt.Wd.count(Val.cell(v, a, uc)) == View.count(Fl.Val.view(v)) : Nat}, v, a, uc, Nil{}, 0n, term, +_ => +e => +_ => +_ => +_ => e)

def test.ctor(v: Fl.Val, +j: List<&2, Word(8n)>, +a: Nat, +uc: Bool, term: Ss.T(Fl.Val.is_term(v))) -> {Nt.Test.run(Nt.Test.ctor{j}, Val.cell(v, a, uc), Nt.Wd.none{}) == Some{Nt.Label.is(View.label(Fl.Val.view(v)), j)} : Maybe<&2, Bool>}:
  cell.use({Nt.Test.run(Nt.Test.ctor{j}, Val.cell(v, a, uc), Nt.Wd.none{}) == Some{Nt.Label.is(View.label(Fl.Val.view(v)), j)} : Maybe<&2, Bool>}, v, a, uc, j, 0n, term, +_ => +_ => +e => +_ => +_ => e)

def test.exact(v: Fl.Val, +j: List<&2, Word(8n)>, +m: Nat, +a: Nat, +uc: Bool, term: Ss.T(Fl.Val.is_term(v))) -> {Nt.Test.run(Nt.Test.exact{j, m}, Val.cell(v, a, uc), Nt.Wd.none{}) == Some{Bool.and(Nt.Label.is(View.label(Fl.Val.view(v)), j), Nat.is_eq(m, View.count(Fl.Val.view(v))))} : Maybe<&2, Bool>}:
  cell.use({Nt.Test.run(Nt.Test.exact{j, m}, Val.cell(v, a, uc), Nt.Wd.none{}) == Some{Bool.and(Nt.Label.is(View.label(Fl.Val.view(v)), j), Nat.is_eq(m, View.count(Fl.Val.view(v))))} : Maybe<&2, Bool>}, v, a, uc, j, m, term, +_ => +_ => +_ => +e => +_ => e)

def test.count(v: Fl.Val, +j: List<&2, Word(8n)>, +m: Nat, +a: Nat, +uc: Bool, term: Ss.T(Fl.Val.is_term(v))) -> {Nt.Test.run(Nt.Test.count{j, m}, Val.cell(v, a, uc), Nt.Wd.none{}) == Nt.Test.count.if(Nt.Label.is(View.label(Fl.Val.view(v)), j), m, View.count(Fl.Val.view(v))) : Maybe<&2, Bool>}:
  cell.use({Nt.Test.run(Nt.Test.count{j, m}, Val.cell(v, a, uc), Nt.Wd.none{}) == Nt.Test.count.if(Nt.Label.is(View.label(Fl.Val.view(v)), j), m, View.count(Fl.Val.view(v))) : Maybe<&2, Bool>}, v, a, uc, j, m, term, +_ => +_ => +_ => +_ => +e => e)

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
    case Fl.Val.lab{+j}:
      K.ff({Nt.Wd.is_data(Tree.word(Re.Ctor.tree(Fl.Val.length(Fl.Val.lab{j}), k, Fl.Val.is_data(Fl.Val.ctor{k, Fl.Val.lab{j}}), Re.Val.tree(Fl.Val.lab{j}, True{})), a)) == Fl.Val.is_data(Fl.Val.ctor{k, Fl.Val.lab{j}}) : Bool}, good)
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

type DataOk<v: Fl.Val, a: Ad> is Data:
  DataOk{
    d: {Nt.Wd.is_data(Val.word(v, a)) == Fl.Val.is_data(v) : Bool},
    t: {Nt.Test.run(Nt.Test.data{}, Val.word(v, a), Nt.Wd.none{}) == Some{Fl.Val.is_data(v)} : Maybe<&2, Bool>}
  }

def data.run(+v: Fl.Val, +a: Ad, term: Ss.T(Fl.Val.is_term(v)), +ed: {Nt.Wd.is_data(Val.word(v, a)) == Fl.Val.is_data(v) : Bool}) -> DataOk<v, a>:
  DataOk{
    ed,
    %Equal.sym(Nt.Sort, Nt.Wd.sort(Val.word(v, a)), Nt.Sort.value{}, word.sort(v, a, term)) : {Nt.Test.run.if(Nt.Test.is_ok(Nt.Test.data{}, _), Some{Nt.Wd.is_data(Val.word(v, a))}) == Some{Fl.Val.is_data(v)} : Maybe<&2, Bool>}
    %Equal.sym(Bool, Nt.Wd.is_data(Val.word(v, a)), Fl.Val.is_data(v), ed) : {Some{_} == Some{Fl.Val.is_data(v)} : Maybe<&2, Bool>}
    {==}
  }

def data.ok(v: Fl.Val, +a: Ad, term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{}))) -> DataOk<v, a>:
  match v:
    case Fl.Val.lab{+k}:
      DataOk{{==}, {==}}
    case Fl.Val.rfl{}:
      DataOk{{==}, {==}}
    case Fl.Val.opq{}:
      DataOk{{==}, {==}}
    case Fl.Val.tup{+q, +x, +z}:
      DataOk{{==}, {==}}
    case Fl.Val.ctor{+k, +vs}:
      data.run(Fl.Val.ctor{k, vs}, a, {==}, fields.end(vs, k, a, K.and.r(Nat.is_lt(Fl.Val.length(vs), 16n), Re.Val.is_good(vs, Re.Place.fields{}), good)))
    case Fl.Val.nat{0n}:
      DataOk{{==}, {==}}
    case Fl.Val.nat{1n+(+n)}:
      DataOk{{==}, {==}}
    case Fl.Val.u32{U32{+u}}:
      DataOk{{==}, {==}}
    case Fl.Val.word{0n, +w}:
      DataOk{{==}, {==}}
    case Fl.Val.word{1n+(+n), WCon{+b, +t}}:
      DataOk{{==}, {==}}
    case Fl.Val.odd{+k}:
      K.ff(DataOk<Fl.Val.odd{k}, a>, term)
    case Fl.Val.fun{+f, +vs}:
      data.run(Fl.Val.fun{f, vs}, a, {==}, held.data(Fl.Val.length(vs), Nt.Wd.fun{f}, Nt.Cell.fun{}, f, Re.Val.tree(vs, True{}), a, {==}))
    case Fl.Val.exp{+f, +vs}:
      data.run(Fl.Val.exp{f, vs}, a, {==}, held.data(Fl.Val.length(vs), Nt.Wd.exp{f}, Nt.Cell.exp{}, f, Re.Val.tree(vs, True{}), a, {==}))
    case Fl.Val.nil{}:
      K.ff(DataOk<Fl.Val.nil{}, a>, term)
    case Fl.Val.con{+x, +z}:
      K.ff(DataOk<Fl.Val.con{x, z}, a>, term)

def data.d(-v: Fl.Val, -a: Ad, ok: DataOk<v, a>) -> {Nt.Wd.is_data(Val.word(v, a)) == Fl.Val.is_data(v) : Bool}:
  match ok:
    case DataOk{+d, +_}:
      d

def data.t(-v: Fl.Val, -a: Ad, ok: DataOk<v, a>) -> {Nt.Test.run(Nt.Test.data{}, Val.word(v, a), Nt.Wd.none{}) == Some{Fl.Val.is_data(v)} : Maybe<&2, Bool>}:
  match ok:
    case DataOk{+_, +t}:
      t

# a word says whether its value is Data
def word.data(v: Fl.Val, +a: Ad, term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{}))) -> {Nt.Wd.is_data(Val.word(v, a)) == Fl.Val.is_data(v) : Bool}:
  data.d(v, a, data.ok(v, a, term, good))

def test.data(v: Fl.Val, +a: Ad, term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{}))) -> {Nt.Test.run(Nt.Test.data{}, Val.word(v, a), Nt.Wd.none{}) == Some{Fl.Val.is_data(v)} : Maybe<&2, Bool>}:
  data.t(v, a, data.ok(v, a, term, good))
