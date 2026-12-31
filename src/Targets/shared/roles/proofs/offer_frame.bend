# roles: the values of the frame that waits
# =========================================
#
# A word that holds a frame points to its header, the frame below, and its values: these are the words that Fun.levels reads.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_heap.bend as Sh
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_pt.bend as Spt
import ./slots_table.bend as T
import ./block_spec.bend as S
import ./said_base.bend as Sb
import ./offer_levels.bend as Lv

# Lists
# -----

# the values of vs, the last one first, before those of acc
def Back(vs: Fl.Val, acc: Lv.Vals()) -> Lv.Vals():
  match vs:
    case Fl.Val.con{x, rest}:
      Back(rest, Con{x, acc})
    case _:
      acc

def Drop(n: Nat, t: Gc.Tree) -> Gc.Tree:
  match n t:
    case 0n t0:
      t0
    case 1n+p Gc.Tree.con{_, rest}:
      Drop(p, rest)
    case _ _:
      Gc.Tree.nil{}

def nil.con(-g: Data, -x: Gc.Tree, -xs: Gc.Tree, h: {Gc.Tree.nil{} == Gc.Tree.con{x, xs} : Gc.Tree}) -> g:
  K.zero.succ(g, Gc.Tree.count(xs), Equal.cong(Gc.Tree, Nat, t => Gc.Tree.count(t), Gc.Tree.nil{}, Gc.Tree.con{x, xs}, h))

def Head(t: Gc.Tree) -> Gc.Tree:
  match t:
    case Gc.Tree.con{x, _}:
      x
    case _:
      Gc.Tree.nil{}

def Tail(t: Gc.Tree) -> Gc.Tree:
  match t:
    case Gc.Tree.con{_, xs}:
      xs
    case _:
      Gc.Tree.nil{}

# the item n, and what comes after it
def drop.at(n: Nat, t: Gc.Tree, +x: Gc.Tree, +xs: Gc.Tree, +h: {Drop(n, t) == Gc.Tree.con{x, xs} : Gc.Tree}) -> Gc.And({Hp.Tree.at(t, n) == Some{x} : Maybe<&2, Gc.Tree>}, {Drop(1n+n, t) == xs : Gc.Tree}):
  match n t h:
    case 0n Gc.Tree.con{+y, +ys} +h:
      (Equal.cong(Gc.Tree, Maybe<&2, Gc.Tree>, z => Some{Head(z)}, Gc.Tree.con{y, ys}, Gc.Tree.con{x, xs}, h), Equal.cong(Gc.Tree, Gc.Tree, z => Tail(z), Gc.Tree.con{y, ys}, Gc.Tree.con{x, xs}, h))
    case 1n+(+p) Gc.Tree.con{+y, +ys} +h:
      drop.at(p, ys, x, xs, h)
    case 0n Gc.Tree.nil{} +h:
      nil.con(Gc.And({None{} == Some{x} : Maybe<&2, Gc.Tree>}, {Gc.Tree.nil{} == xs : Gc.Tree}), x, xs, h)
    case 1n+(+p) Gc.Tree.nil{} +h:
      nil.con(Gc.And({None{} == Some{x} : Maybe<&2, Gc.Tree>}, {Gc.Tree.nil{} == xs : Gc.Tree}), x, xs, h)
    case 0n Gc.Tree.leaf{+w} +h:
      K.zero.succ(Gc.And({None{} == Some{x} : Maybe<&2, Gc.Tree>}, {Gc.Tree.nil{} == xs : Gc.Tree}), Gc.Tree.count(xs), Equal.cong(Gc.Tree, Nat, t => Gc.Tree.count(t), Gc.Tree.leaf{w}, Gc.Tree.con{x, xs}, h))
    case 1n+(+p) Gc.Tree.leaf{+w} +h:
      nil.con(Gc.And({None{} == Some{x} : Maybe<&2, Gc.Tree>}, {Gc.Tree.nil{} == xs : Gc.Tree}), x, xs, h)
    case 0n Gc.Tree.cell{+t, +d, +ys} +h:
      K.zero.succ(Gc.And({None{} == Some{x} : Maybe<&2, Gc.Tree>}, {Gc.Tree.nil{} == xs : Gc.Tree}), Gc.Tree.count(xs), Equal.cong(Gc.Tree, Nat, t => Gc.Tree.count(t), Gc.Tree.cell{t, d, ys}, Gc.Tree.con{x, xs}, h))
    case 1n+(+p) Gc.Tree.cell{+t, +d, +ys} +h:
      nil.con(Gc.And({None{} == Some{x} : Maybe<&2, Gc.Tree>}, {Gc.Tree.nil{} == xs : Gc.Tree}), x, xs, h)

# Words
# -----

# a word that is loaded is the one at the address, before the end
def load.if(b: Bool, +m: T.Mem(), +i: Nat, +v: Nt.Wd, +e: {Nt.Mem.load.if(b, m, i) == Some{v} : Maybe<&2, Nt.Wd>}) -> {Nt.Mem.get(m, i) == v : Nt.Wd}:
  match b e:
    case True{} +e:
      K.some.inj(Nt.Wd, Nt.Mem.get(m, i), v, e)
    case False{} +e:
      K.none.some(Nt.Wd, {Nt.Mem.get(m, i) == v : Nt.Wd}, v, e)

def load.get(+m: T.Mem(), +pages: Nat, +t: Nt.Cell, +d: Bool, +a: Nat, +u: Bool, +i: Nat, +v: Nt.Wd, +e: {Nt.Mem.load(m, pages, Nt.Wd.ptr{t, d, a, u}, i) == Some{v} : Maybe<&2, Nt.Wd>}) -> {Nt.Mem.get(m, Nat.add(i, a)) == v : Nt.Wd}:
  load.if(Nt.Mem.has(Nat.add(i, a), pages), m, Nat.add(i, a), v, e)

# a cell is before what is apart from all cells
def has.apart(ps: Lv.Spots(), +a: Nat, +k: Nat, +p: Nat, h: Gc.Spots.has(ps, a, k), g: Hp.Spots.apart(ps, p, 1n+a)) -> Gc.Le(Nat.add(k, a), p):
  match ps h g:
    case Nil{} h _:
      Empty.absurd(Gc.Le(Nat.add(k, a), p), h)
    case Con{Gc.Spot{+b, +n}, +rest} Inl{Tuple{+eb, +en}} Tuple{Inl{+le}, _}:
      K.ff(Gc.Le(Nat.add(k, a), p), L.le.cycle(a, a, K.le.trans(1n+a, Nat.add(1n+a, p), a, K.le.add(1n+a, p), (%eb : Gc.Le(Nat.add(1n+a, p), _); le)), K.le.refl(a)))
    case Con{Gc.Spot{+b, +n}, +rest} Inl{Tuple{+eb, +en}} Tuple{Inr{+le}, _}:
      %eb : Gc.Le(Nat.add(k, _), p)
      %en : Gc.Le(Nat.add(_, b), p)
      le
    case Con{Gc.Spot{+b, +n}, +rest} Inr{h} Tuple{_, g}:
      has.apart(rest, a, k, p, h, g)

# Values
# ------

# a frame of the function f with the values vs, over the frames fs
def Tree(+f: Nt.Fn, +vs: Fl.Val, +fs: List<&2, Fl.Frame>) -> Gc.Tree:
  Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+Fl.Val.length(vs), f}}, Gc.Tree.con{Re.Frames.tree(fs), Re.Val.tree(vs, True{})}}

def Cell(+f: Nt.Fn, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +m: T.Mem(), +new: Lv.Spots(), +old: Lv.Spots(), +a: Nat, +u: Bool) -> Data:
  Ah.Cell(Nt.Cell.frame{}, False{}, Tree(f, vs, fs), m, new, old, Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, u})

# what the word i holds
def word.at(+m: T.Mem(), +pages: Nat, +new: Lv.Spots(), +old: Lv.Spots(), +a: Nat, +u: Bool, +i: Nat, +x: Gc.Tree,
  h: Hp.Ex(Nt.Wd, v => Gc.And({Nt.Mem.load(m, pages, Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, u}, i) == Some{v} : Maybe<&2, Nt.Wd>}, Ah.Holds(x, m, new, old, v)))) -> Ah.Holds(x, m, new, old, Nt.Mem.get(m, Nat.add(i, a))):
  (+v, (+e, h)) = h
  %Equal.sym(Nt.Wd, Nt.Mem.get(m, Nat.add(i, a)), v, load.get(m, pages, Nt.Cell.frame{}, False{}, a, u, i, v, e)) : Ah.Holds(x, m, new, old, _)
  h

def word.of(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +l: Gc.Lim, +max: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Lv.Spots(), +old: Lv.Spots(), +live: Hp.Live(y, l, max, r, g, new, old), +t: Gc.Tree, +a: Nat, +u: Bool,
  +c: Ah.Cell(Nt.Cell.frame{}, False{}, t, m, new, old, Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, u}), +i: Nat, +x: Gc.Tree, +at: {Hp.Tree.at(t, i) == Some{x} : Maybe<&2, Gc.Tree>}, +value: Ss.T(Sh.Is.value(x))) -> Ah.Holds(x, m, new, old, Nt.Mem.get(m, Nat.add(i, a))):
  word.at(m, Hp.Eng.pages(g), new, old, a, u, i, x,
    Sh.load.of(x, m, new, old, Nt.Cell.frame{}, Nt.Mem.load(m, Hp.Eng.pages(g), Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, u}, i), value, Ah.load(y, fine, l, max, m, r, g, new, old, live, Nt.Cell.frame{}, False{}, t, Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, u}, c, i, x, at)))

# LEMMA: the words of the frame hold its values
def held.all(vs: Fl.Val, +acc: Lv.Vals(), +y: Rt.Layout, +fine: Gc.Layout.fine(y), +l: Gc.Lim, +max: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Lv.Spots(), +old: Lv.Spots(), +live: Hp.Live(y, l, max, r, g, new, old), +t: Gc.Tree, +a: Nat, +u: Bool,
  +c: Ah.Cell(Nt.Cell.frame{}, False{}, t, m, new, old, Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, u}), good: {Re.Val.is_good(vs, Re.Place.held{}) == True{} : Bool}, +d: {Drop(2n+Lv.len(acc), t) == Re.Val.tree(vs, True{}) : Gc.Tree}, h: Lv.Held(acc, m, new, old, a)) ->
  Lv.Held(Back(vs, acc), m, new, old, a):
  match vs good d:
    case Fl.Val.nil{} _ _:
      h
    case Fl.Val.con{+x, +rest} +good +d:
      +i = {2n+Lv.len(acc) : Nat}
      +tx = {Re.Tree.of(x) : Gc.Tree}
      +xs = {Re.Val.tree(rest, True{}) : Gc.Tree}
      +two = {drop.at(i, t, tx, xs, d) : Gc.And({Hp.Tree.at(t, i) == Some{tx} : Maybe<&2, Gc.Tree>}, {Drop(1n+i, t) == xs : Gc.Tree})}
      held.all(rest, Con{x, acc}, y, fine, l, max, m, r, g, new, old, live, t, a, u, c, K.and.r(Re.Val.is_good(x, Re.Place.value{}), Re.Val.is_good(rest, Re.Place.held{}), good), L.snd({Hp.Tree.at(t, i) == Some{tx} : Maybe<&2, Gc.Tree>}, {Drop(1n+i, t) == xs : Gc.Tree}, two),
        ((K.and.l(Re.Val.is_good(x, Re.Place.value{}), Re.Val.is_good(rest, Re.Place.held{}), good), word.of(y, fine, l, max, m, r, g, new, old, live, t, a, u, c, i, tx, L.fst({Hp.Tree.at(t, i) == Some{tx} : Maybe<&2, Gc.Tree>}, {Drop(1n+i, t) == xs : Gc.Tree}, two), Spt.tree.value(x))), h))
    case Fl.Val.lab{+a0} e _:
      K.ff(Lv.Held(Back(Fl.Val.lab{a0}, acc), m, new, old, a), e)
    case Fl.Val.rfl{} e _:
      K.ff(Lv.Held(Back(Fl.Val.rfl{}, acc), m, new, old, a), e)
    case Fl.Val.opq{} e _:
      K.ff(Lv.Held(Back(Fl.Val.opq{}, acc), m, new, old, a), e)
    case Fl.Val.tup{+a0, +a1, +a2} e _:
      K.ff(Lv.Held(Back(Fl.Val.tup{a0, a1, a2}, acc), m, new, old, a), e)
    case Fl.Val.ctor{+a0, +a1} e _:
      K.ff(Lv.Held(Back(Fl.Val.ctor{a0, a1}, acc), m, new, old, a), e)
    case Fl.Val.odd{+a0} e _:
      K.ff(Lv.Held(Back(Fl.Val.odd{a0}, acc), m, new, old, a), e)
    case Fl.Val.nat{+a0} e _:
      K.ff(Lv.Held(Back(Fl.Val.nat{a0}, acc), m, new, old, a), e)
    case Fl.Val.u32{+a0} e _:
      K.ff(Lv.Held(Back(Fl.Val.u32{a0}, acc), m, new, old, a), e)
    case Fl.Val.word{+a0, +a1} e _:
      K.ff(Lv.Held(Back(Fl.Val.word{a0, a1}, acc), m, new, old, a), e)
    case Fl.Val.fun{+a0, +a1} e _:
      K.ff(Lv.Held(Back(Fl.Val.fun{a0, a1}, acc), m, new, old, a), e)
    case Fl.Val.exp{+a0, +a1} e _:
      K.ff(Lv.Held(Back(Fl.Val.exp{a0, a1}, acc), m, new, old, a), e)

# The frame
# ---------

def back.len(vs: Fl.Val, +acc: Lv.Vals()) -> {Lv.len(Back(vs, acc)) == Nat.add(Fl.Val.length(vs), Lv.len(acc)) : Nat}:
  match vs:
    case Fl.Val.con{+x, +rest}:
      Equal.trans(Nat, Lv.len(Back(rest, Con{x, acc})), Nat.add(Fl.Val.length(rest), 1n+Lv.len(acc)), 1n+Nat.add(Fl.Val.length(rest), Lv.len(acc)), back.len(rest, Con{x, acc}), K.add.succ(Fl.Val.length(rest), Lv.len(acc)))
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.u32{_}:
      {==}
    case Fl.Val.word{_, _}:
      {==}
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.nil{}:
      {==}

# the entries of the values of vs, the level i first
def Masked(vs: Fl.Val, +mask: U32, +i: Nat) -> Lv.Es():
  match vs:
    case Fl.Val.con{x, rest}:
      Con{Lv.Level(Lv.Stays(mask, i), x), Masked(rest, mask, 1n+i)}
    case _:
      Nil{}

# LEMMA: they are the ones that Fun.levels leaves
def masked.is(vs: Fl.Val, +acc: Lv.Vals(), +mask: U32, +es: Lv.Es()) -> {Lv.Entries(Back(vs, acc), mask, es) == Lv.Entries(acc, mask, List.append(&2, S.Entry, Masked(vs, mask, 1n+Lv.len(acc)), es)) : Lv.Es()}:
  match vs:
    case Fl.Val.con{+x, +rest}:
      masked.is(rest, Con{x, acc}, mask, es)
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.u32{_}:
      {==}
    case Fl.Val.word{_, _}:
      {==}
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.nil{}:
      {==}

# where the frame is: before what is past all cells
def Where(+y: Rt.Layout, +f: Nt.Fn, +vs: Fl.Val, +m: T.Mem(), +r: Gc.Regs, +new: Lv.Spots(), +old: Lv.Spots(), +w: Nt.Wd) -> Data:
  Hp.Ex(Nat, a => Hp.Ex(Bool, u => Gc.And({w == Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, u} : Nt.Wd}, Gc.And({Nt.Mem.get(m, a) == Nt.Wd.hdr{2n+Fl.Val.length(vs), f} : Nt.Wd},
    Gc.And(Gc.Le(2n+Nat.add(Fl.Val.length(vs), a), Hp.Regs.free(y, r)), Lv.Held(Back(vs, Nil{}), m, new, old, a))))))

def head.is(-m: T.Mem(), -new: Lv.Spots(), -old: Lv.Spots(), +hd: Nt.Wd, +w: Nt.Wd, h: Gc.Holds(Gc.Tree.leaf{hd}, m, new, old, w)) -> {w == hd : Nt.Wd}:
  (e, _) = h
  Equal.sym(Nt.Wd, hd, w, e)

def count.ctor(n: Nat, -k: List<&2, Word(8n)>, -d: Bool, -xs: Gc.Tree) -> {Gc.Tree.count(Re.Ctor.tree(n, k, d, xs)) == 0n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def count.held(n: Nat, -w: Nt.Wd, -t: Nt.Cell, -f: Nt.Fn, -xs: Gc.Tree) -> {Gc.Tree.count(Re.Held.tree(n, w, t, f, xs)) == 0n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def count.vals(vs: Fl.Val) -> {Gc.Tree.count(Re.Val.tree(vs, True{})) == Fl.Val.length(vs) : Nat}:
  match vs:
    case Fl.Val.con{_, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, Gc.Tree.count(Re.Val.tree(rest, True{})), Fl.Val.length(rest), count.vals(rest))
    case Fl.Val.ctor{+k, +xs}:
      count.ctor(Fl.Val.length(xs), k, Fl.Val.is_data(Fl.Val.ctor{k, xs}), Re.Val.tree(xs, True{}))
    case Fl.Val.fun{+f, +xs}:
      count.held(Fl.Val.length(xs), Nt.Wd.fun{f}, Nt.Cell.fun{}, f, Re.Val.tree(xs, True{}))
    case Fl.Val.exp{+f, +xs}:
      count.held(Fl.Val.length(xs), Nt.Wd.exp{f}, Nt.Cell.exp{}, f, Re.Val.tree(xs, True{}))
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.u32{_}:
      {==}
    case Fl.Val.word{_, _}:
      {==}
    case Fl.Val.nil{}:
      {==}

def count.is(+f: Nt.Fn, +vs: Fl.Val, +fs: List<&2, Fl.Frame>) -> {Gc.Tree.count(Tree(f, vs, fs)) == 2n+Fl.Val.length(vs) : Nat}:
  Equal.cong(Nat, Nat, n => 2n+n, Gc.Tree.count(Re.Val.tree(vs, True{})), Fl.Val.length(vs), count.vals(vs))

def below.of(+new: Lv.Spots(), +old: Lv.Spots(), +t: Gc.Tree, +m: T.Mem(), +a: Nat, +p: Nat, ap: Gc.And(Hp.Spots.apart(new, p, 1n+a), Hp.Spots.apart(old, p, 1n+a)), +four: Gc.Le(4n, p), h: Kp.Cell.in(Nt.Cell.frame{}, t, m, new, old, a)) -> Gc.Le(Nat.add(Gc.Tree.count(t), a), p):
  match ap h:
    case Tuple{an, _} Tuple{_, Tuple{_, Inl{Tuple{h, _}}}}:
      has.apart(new, a, Gc.Tree.count(t), p, h, an)
    case Tuple{_, ao} Tuple{_, Tuple{_, Inr{Inl{Tuple{h, _}}}}}:
      has.apart(old, a, Gc.Tree.count(t), p, h, ao)
    case Tuple{_, _} Tuple{_, Tuple{_, Inr{Inr{Tuple{_, Tuple{ea, Tuple{en, _}}}}}}}:
      %Equal.sym(Nat, a, 2n, ea) : Gc.Le(Nat.add(Gc.Tree.count(t), _), p)
      %Equal.sym(Nat, Gc.Tree.count(t), 2n, en) : Gc.Le(Nat.add(_, 2n), p)
      four

def below.free(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +r: Gc.Regs, +new: Lv.Spots(), +old: Lv.Spots(), +fit: Gc.Regs.fit(y, r, new, old), +after: Gc.Le(4n, Rt.Layout.start(y)), +t: Gc.Tree, +m: T.Mem(), +a: Nat, h: Kp.Cell.in(Nt.Cell.frame{}, t, m, new, old, a)) -> Gc.Le(Nat.add(Gc.Tree.count(t), a), Hp.Regs.free(y, r)):
  +p = Hp.Regs.free(y, r)
  below.of(new, old, t, m, a, p, L.snd(Gc.Le(4n, p), Gc.And(Hp.Spots.apart(new, p, 1n+a), Hp.Spots.apart(old, p, 1n+a)), Hp.apart.free(y, fine, r, new, old, fit, p, 1n+a, K.le.refl(p))),
    K.le.trans(4n, Rt.Layout.start(y), p, after, Sb.free.start(y, fine, r, new, old, fit)), h)

def open.of(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +after: Gc.Le(4n, Rt.Layout.start(y)), +l: Gc.Lim, +max: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Lv.Spots(), +old: Lv.Spots(), +live: Hp.Live(y, l, max, r, g, new, old), +f: Nt.Fn, +vs: Fl.Val, +fs: List<&2, Fl.Frame>,
  +good: {Re.Val.is_good(vs, Re.Place.held{}) == True{} : Bool}, +w: Nt.Wd, +c: Ah.Cell(Nt.Cell.frame{}, False{}, Tree(f, vs, fs), m, new, old, w), +ys: Gc.Tree, +n: {Gc.Tree.count(ys) == Gc.Tree.count(Tree(f, vs, fs)) : Nat},
  h: Hp.Ex(Nat, a => Hp.Ex(Bool, o => Gc.And({w == Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, o} : Nt.Wd}, Kp.Cell.in(Nt.Cell.frame{}, ys, m, new, old, a))))) -> Where(y, f, vs, m, r, new, old, w):
  (+a, (+u, (+e, in))) = h
  +t = Tree(f, vs, fs)
  +hd = {Nt.Wd.hdr{2n+Fl.Val.length(vs), f} : Nt.Wd}
  +c2 = {(%e : Ah.Cell(Nt.Cell.frame{}, False{}, t, m, new, old, _); c) : Ah.Cell(Nt.Cell.frame{}, False{}, t, m, new, old, Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, u})}
  (a, (u, (e, (head.is(m, new, old, hd, Nt.Mem.get(m, a), Ah.leaf(hd, m, new, old, Nt.Mem.get(m, a), word.of(y, fine, l, max, m, r, g, new, old, live, t, a, u, c2, 0n, Gc.Tree.leaf{hd}, {==}, {==}))),
    ((%count.is(f, vs, fs) : Gc.Le(Nat.add(_, a), Hp.Regs.free(y, r)); %n : Gc.Le(Nat.add(_, a), Hp.Regs.free(y, r)); below.free(y, fine, r, new, old, Wr.live.fit(y, l, max, r, g, new, old, live), after, ys, m, a, in)),
      held.all(vs, Nil{}, y, fine, l, max, m, r, g, new, old, live, t, a, u, c2, good, {==}, Unit{}))))))

def open.cell(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +after: Gc.Le(4n, Rt.Layout.start(y)), +l: Gc.Lim, +max: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Lv.Spots(), +old: Lv.Spots(), +live: Hp.Live(y, l, max, r, g, new, old), +f: Nt.Fn, +vs: Fl.Val, +fs: List<&2, Fl.Frame>,
  +good: {Re.Val.is_good(vs, Re.Place.held{}) == True{} : Bool}, +w: Nt.Wd, c: Ah.Cell(Nt.Cell.frame{}, False{}, Tree(f, vs, fs), m, new, old, w)) -> Where(y, f, vs, m, r, new, old, w):
  match c:
    case Inl{+p}:
      open.of(y, fine, after, l, max, m, r, g, new, old, live, f, vs, fs, good, w, Inl{p}, Tree(f, vs, fs), {==}, Kp.cell.inv(Nt.Cell.frame{}, False{}, Tree(f, vs, fs), m, new, old, w, p))
    case Inr{Tuple{+ds, Tuple{+dir, Tuple{+ys, Tuple{+rep, +p}}}}}:
      open.of(y, fine, after, l, max, m, r, g, new, old, live, f, vs, fs, good, w, Inr{(ds, (dir, (ys, (rep, p))))}, ys, Ah.less.count(Tree(f, vs, fs), ys, Ah.rep.less(ds, Tree(f, vs, fs), ys, rep)), Kp.cell.inv(Nt.Cell.frame{}, False{}, ys, m, new, old, w, p))

# FACT: what the word of a frame says
def open(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +after: Gc.Le(4n, Rt.Layout.start(y)), +l: Gc.Lim, +max: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Lv.Spots(), +old: Lv.Spots(), +live: Hp.Live(y, l, max, r, g, new, old), +f: Nt.Fn, +vs: Fl.Val, +fs: List<&2, Fl.Frame>,
  +good: {Re.Val.is_good(vs, Re.Place.held{}) == True{} : Bool}, +w: Nt.Wd, h: Ah.Holds(Re.Frames.tree(Con{Fl.Frame{f, vs}, fs}), m, new, old, w)) -> Where(y, f, vs, m, r, new, old, w):
  open.cell(y, fine, after, l, max, m, r, g, new, old, live, f, vs, fs, good, w, Ah.solid(Nt.Cell.frame{}, False{}, Tree(f, vs, fs), m, new, old, w, {==}, h))
