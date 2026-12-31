# collector of a lane: the cells that some roots reach
# ====================================================
#
# Where memory is counted, the trees of the roots say how many words a program may have. The memory may hold more cells than they reach. Picked keeps the others out of the
# lists of cells, and each list of cells is still what the collector needs.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_keep.bend as Kp
import ./gc_mem.bend as M
import ./gc_marks.bend as Mk
import ./gc_write.bend as Wr
import ./gc_young.bend as Yo
import ./lane_shown.bend as Sh

def Spots() -> Data:
  List<&2, Sp.Spot>

def Words() -> Data:
  List<&2, Nt.Wd>

# What a tree reaches
# -------------------

# the cells of the tree x at p, once for each time that the tree has them
def Hits(x: Sp.Tree, +m: Words(), p: Sp.At) -> Spots():
  match x p:
    case Sp.Tree.cell{_, _, +xs} Sp.At.word{+w}:
      Con{Sp.Spot{Sh.Wd.at(w), Sp.Tree.count(xs)}, Hits(xs, m, Sp.At.list{Sh.Wd.at(w)})}
    case Sp.Tree.con{z, xs} Sp.At.list{+a}:
      Kp.app(Hits(z, m, Sp.At.word{Nt.Mem.get(m, a)}), Hits(xs, m, Sp.At.list{1n+a}))
    case _ _:
      Nil{}

# those of the words ws
def Hits.all(xs: Sp.Tree, +m: Words(), ws: Words()) -> Spots():
  match xs ws:
    case Sp.Tree.con{x, rest} Con{w, more}:
      Kp.app(Hits(x, m, Sp.At.word{w}), Hits.all(rest, m, more))
    case _ _:
      Nil{}

def sum.le(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +h: Sp.Le(a, c), +g: Sp.Le(b, d)) -> Sp.Le(Nat.add(a, b), Nat.add(c, d)):
  L.lin([a, b, c, d], L.P{L.V{0n}, L.V{1n}}, L.P{L.V{2n}, L.V{3n}}, [L.F{L.V{0n}, L.V{2n}}, L.F{L.V{1n}, L.V{3n}}], (h, (g, Unit{})), {==})

def size.sum(+ps: Spots(), +qs: Spots(), +c: Nat, +d: Nat, +h: Sp.Le(Mk.Size(ps), c), +g: Sp.Le(Mk.Size(qs), d)) -> Sp.Le(Mk.Size(Kp.app(ps, qs)), Nat.add(c, d)):
  %Equal.sym(Nat, Mk.Size(Kp.app(ps, qs)), Nat.add(Mk.Size(ps), Mk.Size(qs)), Yo.size.app(ps, qs)) : Sp.Le(_, Nat.add(c, d))
  sum.le(Mk.Size(ps), Mk.Size(qs), c, d, h, g)

# LEMMA: they have no more words than the tree
def hits.size(x: Sp.Tree, +m: Words(), p: Sp.At) -> Sp.Le(Mk.Size(Hits(x, m, p)), Sp.Tree.words(x)):
  match x p:
    case Sp.Tree.cell{_, _, +xs} Sp.At.word{+w}:
      K.le.mono(Sp.Tree.count(xs), Mk.Size(Hits(xs, m, Sp.At.list{Sh.Wd.at(w)})), Sp.Tree.words(xs), hits.size(xs, m, Sp.At.list{Sh.Wd.at(w)}))
    case Sp.Tree.con{+z, +xs} Sp.At.list{+a}:
      size.sum(Hits(z, m, Sp.At.word{Nt.Mem.get(m, a)}), Hits(xs, m, Sp.At.list{1n+a}), Sp.Tree.words(z), Sp.Tree.words(xs), hits.size(z, m, Sp.At.word{Nt.Mem.get(m, a)}), hits.size(xs, m, Sp.At.list{1n+a}))
    case Sp.Tree.cell{_, _, +xs} Sp.At.list{_}:
      K.le.of_zero(Nat.add(Sp.Tree.count(xs), Sp.Tree.words(xs)))
    case Sp.Tree.con{+z, +xs} Sp.At.word{_}:
      K.le.of_zero(Nat.add(Sp.Tree.words(z), Sp.Tree.words(xs)))
    case Sp.Tree.leaf{_} Sp.At.word{_}:
      {==}
    case Sp.Tree.leaf{_} Sp.At.list{_}:
      {==}
    case Sp.Tree.nil{} Sp.At.word{_}:
      {==}
    case Sp.Tree.nil{} Sp.At.list{_}:
      {==}

def hits.all.size(xs: Sp.Tree, +m: Words(), ws: Words()) -> Sp.Le(Mk.Size(Hits.all(xs, m, ws)), Sp.Tree.words(xs)):
  match xs ws:
    case Sp.Tree.con{+x, +rest} Con{+w, +more}:
      size.sum(Hits(x, m, Sp.At.word{w}), Hits.all(rest, m, more), Sp.Tree.words(x), Sp.Tree.words(rest), hits.size(x, m, Sp.At.word{w}), hits.all.size(rest, m, more))
    case Sp.Tree.con{+x, +rest} Nil{}:
      K.le.of_zero(Nat.add(Sp.Tree.words(x), Sp.Tree.words(rest)))
    case Sp.Tree.nil{} _:
      {==}
    case Sp.Tree.leaf{_} _:
      {==}
    case Sp.Tree.cell{_, _, +xs} _:
      K.le.of_zero(Nat.add(Sp.Tree.count(xs), Sp.Tree.words(xs)))

# Cells of a list
# ---------------

def Is(+p: Sp.Spot, +a: Nat, +n: Nat) -> Bool:
  match p:
    case Sp.Spot{b, k}:
      Nat.is_eq(b, a) && Nat.is_eq(k, n)

# whether the n words at a are one of hs
def Hit(hs: Spots(), +a: Nat, +n: Nat) -> Bool:
  match hs:
    case Nil{}:
      False{}
    case Con{p, rest}:
      Bool.or(Is(p, a, n), Hit(rest, a, n))

# each of js is one of hs
def Met(js: Spots(), +hs: Spots()) -> Data:
  match js:
    case Nil{}:
      Unit
    case Con{Sp.Spot{+a, +n}, rest}:
      Sp.And({Hit(hs, a, n) == True{} : Bool}, Met(rest, hs))

def met.left(js: Spots(), +qs: Spots(), +hs: Spots(), h: Met(Kp.app(js, qs), hs)) -> Met(js, hs):
  match js h:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{_, _}, +rest} Tuple{e, t}:
      (e, met.left(rest, qs, hs, t))

def met.right(js: Spots(), +qs: Spots(), +hs: Spots(), h: Met(Kp.app(js, qs), hs)) -> Met(qs, hs):
  match js h:
    case Nil{} h0:
      h0
    case Con{Sp.Spot{_, _}, +rest} Tuple{_, t}:
      met.right(rest, qs, hs, t)

def met.app(js: Spots(), +qs: Spots(), +hs: Spots(), h: Met(js, hs), g: Met(qs, hs)) -> Met(Kp.app(js, qs), hs):
  match js h:
    case Nil{} _:
      g
    case Con{Sp.Spot{_, _}, +rest} Tuple{e, t}:
      (e, met.app(rest, qs, hs, t, g))

def or.right(a: Bool, -b: Bool, e: {b == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      e

def met.more(js: Spots(), +hs: Spots(), +p: Sp.Spot, h: Met(js, hs)) -> Met(js, Con{p, hs}):
  match js h:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+a, +n}, +rest} Tuple{e, t}:
      (or.right(Is(p, a, n), Hit(hs, a, n), e), met.more(rest, hs, p, t))

def is.same(+a: Nat, +n: Nat) -> {Is(Sp.Spot{a, n}, a, n) == True{} : Bool}:
  K.and.i(Nat.is_eq(a, a), Nat.is_eq(n, n), K.eq.refl(a), K.eq.refl(n))

def or.left(-a: Bool, +b: Bool, e: {a == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, e) : {Bool.or(_, b) == True{} : Bool}
  {==}

def met.refl(js: Spots()) -> Met(js, js):
  match js:
    case Nil{}:
      Unit{}
    case Con{Sp.Spot{+a, +n}, +rest}:
      (or.left(Is(Sp.Spot{a, n}, a, n), Hit(rest, a, n), is.same(a, n)), met.more(rest, rest, Sp.Spot{a, n}, met.refl(rest)))

# The cells of ps that are among hs
# ---------------------------------

def Picked.if(b: Bool, +a: Nat, +n: Nat, ps: Spots()) -> Spots():
  match b:
    case True{}:
      Con{Sp.Spot{a, 1n+n}, ps}
    case False{}:
      ps

# with the marks of the old space
def Picked(ps: Spots(), +hs: Spots()) -> Spots():
  match ps:
    case Nil{}:
      Nil{}
    case Con{Sp.Spot{+a, 0n}, rest}:
      Con{Sp.Spot{a, 0n}, Picked(rest, hs)}
    case Con{Sp.Spot{+a, 1n+(+n)}, rest}:
      Picked.if(Hit(hs, a, 1n+n), a, n, Picked(rest, hs))

def has.if(b: Bool, +a: Nat, +n: Nat, +ps: Spots(), +c: Nat, +k: Nat, h: Sp.Spots.has(ps, c, k)) -> Sp.Spots.has(Picked.if(b, a, n, ps), c, k):
  match b:
    case True{}:
      Inr{h}
    case False{}:
      h

def has.now(+b: Bool, +a: Nat, +n: Nat, +ps: Spots(), +e: {b == True{} : Bool}) -> Sp.Spots.has(Picked.if(b, a, n, ps), a, 1n+n):
  %Equal.sym(Bool, b, True{}, e) : Sp.Spots.has(Picked.if(_, a, n, ps), a, 1n+n)
  Inl{({==}, {==})}

def picked.has(ps: Spots(), +hs: Spots(), +a: Nat, +n: Nat, h: Sp.Spots.has(ps, a, n), +e: {Hit(hs, a, n) == True{} : Bool}) -> Sp.Spots.has(Picked(ps, hs), a, n):
  match ps h:
    case Nil{} g:
      match g:
    case Con{Sp.Spot{_, 0n}, _} Inl{g}:
      Inl{g}
    case Con{Sp.Spot{_, 0n}, +rest} Inr{g}:
      Inr{picked.has(rest, hs, a, n, g, e)}
    case Con{Sp.Spot{+b, 1n+(+k)}, +rest} Inl{Tuple{+f, +g}}:
      %f : Sp.Spots.has(Picked.if(Hit(hs, b, 1n+k), b, k, Picked(rest, hs)), _, n)
      %g : Sp.Spots.has(Picked.if(Hit(hs, b, 1n+k), b, k, Picked(rest, hs)), b, _)
      has.now(Hit(hs, b, 1n+k), b, k, Picked(rest, hs), (%Equal.sym(Nat, b, a, f) : {Hit(hs, _, 1n+k) == True{} : Bool}; %Equal.sym(Nat, 1n+k, n, g) : {Hit(hs, a, _) == True{} : Bool}; e))
    case Con{Sp.Spot{+b, 1n+(+k)}, +rest} Inr{g}:
      has.if(Hit(hs, b, 1n+k), b, k, Picked(rest, hs), a, n, picked.has(rest, hs, a, n, g, e))

# the marks stay where they are
def below.if(b: Bool, +a: Nat, +n: Nat, +ps: Spots(), +c: Nat) -> {Sp.Spots.below(Picked.if(b, a, n, ps), c) == Sp.Spots.below(ps, c) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def past.if(b: Bool, +a: Nat, +n: Nat, +ps: Spots()) -> {Sp.Spots.past(Picked.if(b, a, n, ps)) == Sp.Spots.past(ps) : Spots()}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def picked.below(ps: Spots(), +hs: Spots(), +c: Nat) -> {Sp.Spots.below(Picked(ps, hs), c) == Sp.Spots.below(ps, c) : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{Sp.Spot{_, 0n}, _}:
      {==}
    case Con{Sp.Spot{+a, 1n+(+n)}, +rest}:
      Equal.trans(Bool, Sp.Spots.below(Picked.if(Hit(hs, a, 1n+n), a, n, Picked(rest, hs)), c), Sp.Spots.below(Picked(rest, hs), c), Sp.Spots.below(rest, c), below.if(Hit(hs, a, 1n+n), a, n, Picked(rest, hs), c), picked.below(rest, hs, c))

def picked.past(ps: Spots(), +hs: Spots()) -> {Sp.Spots.past(Picked(ps, hs)) == Picked(Sp.Spots.past(ps), hs) : Spots()}:
  match ps:
    case Nil{}:
      {==}
    case Con{Sp.Spot{_, 0n}, _}:
      {==}
    case Con{Sp.Spot{+a, 1n+(+n)}, +rest}:
      Equal.trans(Spots(), Sp.Spots.past(Picked.if(Hit(hs, a, 1n+n), a, n, Picked(rest, hs))), Sp.Spots.past(Picked(rest, hs)), Picked(Sp.Spots.past(rest), hs), past.if(Hit(hs, a, 1n+n), a, n, Picked(rest, hs)), picked.past(rest, hs))

def picked.pick(b: Bool, +ps: Spots(), +hs: Spots()) -> {Bool.pick(Spots(), b, Sp.Spots.past(Picked(ps, hs)), Picked(ps, hs)) == Picked(Bool.pick(Spots(), b, Sp.Spots.past(ps), ps), hs) : Spots()}:
  match b:
    case True{}:
      picked.past(ps, hs)
    case False{}:
      {==}

def picked.gen(+ps: Spots(), +hs: Spots(), +c: Nat) -> {Sp.Spots.gen(Picked(ps, hs), c) == Picked(Sp.Spots.gen(ps, c), hs) : Spots()}:
  %Equal.sym(Bool, Sp.Spots.below(Picked(ps, hs), c), Sp.Spots.below(ps, c), picked.below(ps, hs, c)) : {Bool.pick(Spots(), _, Sp.Spots.past(Picked(ps, hs)), Picked(ps, hs)) == Picked(Sp.Spots.gen(ps, c), hs) : Spots()}
  picked.pick(Sp.Spots.below(ps, c), ps, hs)

# The trees
# ---------

def Picks(+xs: Sp.Tree, +m: Words(), +ks: Spots(), +hs: Spots()) -> Type:
  @+new: Spots() -> @+old: Spots() -> @+a: Nat -> Met(Hits(xs, m, Sp.At.list{a}), hs) -> Sh.Sees.list(xs, m, new, old, ks, a) -> Sh.Sees.list(xs, m, Picked(new, hs), Picked(old, hs), ks, a)

def picked.where(+t: Nt.Cell, +xs: Sp.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +hs: Spots(), +a: Nat, +e: {Hit(hs, a, Sp.Tree.count(xs)) == True{} : Bool}, +me: Met(Hits(xs, m, Sp.At.list{a}), hs), wh: Sh.Where(t, xs, m, new, old, ks, a), ih: Picks(xs, m, ks, hs)) ->
  Sh.Where(t, xs, m, Picked(new, hs), Picked(old, hs), ks, a):
  match wh:
    case Inl{(has, kids)}:
      Inl{(picked.has(new, hs, a, Sp.Tree.count(xs), has, e), ih(new, old, a, me, kids))}
    case Inr{Inl{(has, kids)}}:
      Inr{Inl{(picked.has(old, hs, a, Sp.Tree.count(xs), has, e), (%Equal.sym(Spots(), Sp.Spots.gen(Picked(old, hs), a), Picked(Sp.Spots.gen(old, a), hs), picked.gen(old, hs, a)) : Sh.Sees.list(xs, m, Nil{}, _, ks, a); ih(Nil{}, Sp.Spots.gen(old, a), a, me, kids)))}}
    case Inr{Inr{g}}:
      Inr{Inr{g}}

def picked.cell(+t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +hs: Spots(), +w: Nt.Wd, h: Sh.Cell.of(t, d, xs, m, new, old, ks, w), me: Met(Hits(Sp.Tree.cell{t, d, xs}, m, Sp.At.word{w}), hs), ih: Picks(xs, m, ks, hs)) ->
  Sh.Sees.at(Sp.Tree.cell{t, d, xs}, m, Picked(new, hs), Picked(old, hs), ks, Sp.At.word{w}):
  (+a, (+o, (+e, (size, (some, wh))))) = h
  +at = {Equal.cong(Nt.Wd, Nat, u => Sh.Wd.at(u), w, Nt.Wd.ptr{t, d, a, o}, e) : {Sh.Wd.at(w) == a : Nat}}
  +m2 = {(%at : Sp.And({Hit(hs, _, Sp.Tree.count(xs)) == True{} : Bool}, Met(Hits(xs, m, Sp.At.list{_}), hs)); me) : Sp.And({Hit(hs, a, Sp.Tree.count(xs)) == True{} : Bool}, Met(Hits(xs, m, Sp.At.list{a}), hs))}
  Sh.cell.out(t, d, xs, m, Picked(new, hs), Picked(old, hs), ks, a, o, w, e, (size, (some, picked.where(t, xs, m, new, old, ks, hs, a, L.fst({Hit(hs, a, Sp.Tree.count(xs)) == True{} : Bool}, Met(Hits(xs, m, Sp.At.list{a}), hs), m2), L.snd({Hit(hs, a, Sp.Tree.count(xs)) == True{} : Bool}, Met(Hits(xs, m, Sp.At.list{a}), hs), m2), wh, ih))))

# LEMMA: with all that a tree reaches, a place still holds it
def picked.sees(x: Sp.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +hs: Spots(), p: Sp.At, me: Met(Hits(x, m, p), hs), h: Sh.Sees.at(x, m, new, old, ks, p)) -> Sh.Sees.at(x, m, Picked(new, hs), Picked(old, hs), ks, p):
  match x p me h:
    case Sp.Tree.leaf{_} Sp.At.word{_} _ g:
      g
    case Sp.Tree.cell{+t, +d, +xs} Sp.At.word{+w} me0 g:
      picked.cell(t, d, xs, m, new, old, ks, hs, w, Sh.cell.inv(t, d, xs, m, new, old, ks, w, g), me0, +new1 => +old1 => +a => me1 => h0 => picked.sees(xs, m, new1, old1, ks, hs, Sp.At.list{a}, me1, h0))
    case Sp.Tree.nil{} Sp.At.list{_} _ _:
      Unit{}
    case Sp.Tree.con{+z, +xs} Sp.At.list{+a} +me0 Tuple{g, gs}:
      +w = Nt.Mem.get(m, a)
      (picked.sees(z, m, new, old, ks, hs, Sp.At.word{w}, met.left(Hits(z, m, Sp.At.word{w}), Hits(xs, m, Sp.At.list{1n+a}), hs, me0), g), picked.sees(xs, m, new, old, ks, hs, Sp.At.list{1n+a}, met.right(Hits(z, m, Sp.At.word{w}), Hits(xs, m, Sp.At.list{1n+a}), hs, me0), gs))
    case Sp.Tree.leaf{_} Sp.At.list{_} _ g:
      match g:
    case Sp.Tree.cell{_, _, _} Sp.At.list{_} _ g:
      match g:
    case Sp.Tree.nil{} Sp.At.word{_} _ g:
      match g:
    case Sp.Tree.con{_, _} Sp.At.word{_} _ g:
      match g:

# The places of the cells
# -----------------------

def fit.up(ps: Spots(), +lo: Nat, +a: Nat, +hi: Nat, +le: Sp.Le(a, hi), h: Sp.Spots.fit(ps, lo, a)) -> Sp.Spots.fit(ps, lo, hi):
  match ps h:
    case Nil{} g:
      K.le.trans(lo, a, hi, g, le)
    case Con{Sp.Spot{+b, +n}, _} Tuple{s, Tuple{e, t}}:
      (s, (K.le.trans(Nat.add(n, b), a, hi, e, le), t))

def aged.up(ps: Spots(), +lo: Nat, +a: Nat, +hi: Nat, +b: Nat, +le: Sp.Le(a, hi), h: Sp.Spots.aged(ps, lo, a, b)) -> Sp.Spots.aged(ps, lo, hi, b):
  match ps h:
    case Nil{} Tuple{e, g}:
      (e, K.le.trans(lo, a, hi, g, le))
    case Con{Sp.Spot{+c, 0n}, _} Tuple{e, Tuple{g, t}}:
      (e, (K.le.trans(c, a, hi, g, le), t))
    case Con{Sp.Spot{+c, 1n+(+n)}, _} Tuple{g, t}:
      (K.le.trans(Nat.add(1n+n, c), a, hi, g, le), t)

def fit.if(b: Bool, +a: Nat, +n: Nat, +ps: Spots(), +lo: Nat, +hi: Nat, +le: Sp.Le(Nat.add(1n+n, a), hi), h: Sp.Spots.fit(ps, lo, a)) -> Sp.Spots.fit(Picked.if(b, a, n, ps), lo, hi):
  match b:
    case True{}:
      (K.le.of_zero(n), (le, h))
    case False{}:
      fit.up(ps, lo, a, hi, K.le.trans(a, Nat.add(1n+n, a), hi, L.le.up(1n+n, a), le), h)

def aged.if(b: Bool, +a: Nat, +n: Nat, +ps: Spots(), +lo: Nat, +hi: Nat, +c: Nat, +le: Sp.Le(Nat.add(1n+n, a), hi), h: Sp.Spots.aged(ps, lo, a, c)) -> Sp.Spots.aged(Picked.if(b, a, n, ps), lo, hi, c):
  match b:
    case True{}:
      (le, h)
    case False{}:
      aged.up(ps, lo, a, hi, c, K.le.trans(a, Nat.add(1n+n, a), hi, L.le.up(1n+n, a), le), h)

def picked.fit(ps: Spots(), +hs: Spots(), +lo: Nat, +hi: Nat, h: Sp.Spots.fit(ps, lo, hi)) -> Sp.Spots.fit(Picked(ps, hs), lo, hi):
  match ps h:
    case Nil{} g:
      g
    case Con{Sp.Spot{+a, 0n}, +rest} Tuple{s, _}:
      K.ff(Sp.Spots.fit(Picked(Con{Sp.Spot{a, 0n}, rest}, hs), lo, hi), s)
    case Con{Sp.Spot{+a, 1n+(+n)}, +rest} Tuple{_, Tuple{e, t}}:
      fit.if(Hit(hs, a, 1n+n), a, n, Picked(rest, hs), lo, hi, e, picked.fit(rest, hs, lo, a, t))

def picked.aged(ps: Spots(), +hs: Spots(), +lo: Nat, +hi: Nat, +b: Nat, h: Sp.Spots.aged(ps, lo, hi, b)) -> Sp.Spots.aged(Picked(ps, hs), lo, hi, b):
  match ps h:
    case Nil{} g:
      g
    case Con{Sp.Spot{+a, 0n}, +rest} Tuple{e, Tuple{g, t}}:
      (e, (g, picked.fit(rest, hs, lo, a, t)))
    case Con{Sp.Spot{+a, 1n+(+n)}, +rest} Tuple{e, t}:
      aged.if(Hit(hs, a, 1n+n), a, n, Picked(rest, hs), lo, hi, b, e, picked.aged(rest, hs, lo, a, b, t))

# How many words they have
# ------------------------

# each cell of ps starts before c
def Below(ps: Spots(), +c: Nat) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Sp.Spot{_, 0n}, rest}:
      Below(rest, c)
    case Con{Sp.Spot{a, 1n+_}, rest}:
      Sp.And(Sp.Le(1n+a, c), Below(rest, c))

# no two of them start at one place
def Once(ps: Spots()) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Sp.Spot{_, 0n}, rest}:
      Once(rest)
    case Con{Sp.Spot{+a, 1n+_}, +rest}:
      Sp.And(Below(rest, a), Once(rest))

def below.up(ps: Spots(), +c: Nat, +d: Nat, +le: Sp.Le(c, d), h: Below(ps, c)) -> Below(ps, d):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{_, 0n}, +rest} g:
      below.up(rest, c, d, le, g)
    case Con{Sp.Spot{+a, 1n+_}, +rest} Tuple{e, t}:
      (K.le.trans(1n+a, c, d, e, le), below.up(rest, c, d, le, t))

def fit.below(ps: Spots(), +lo: Nat, +hi: Nat, h: Sp.Spots.fit(ps, lo, hi)) -> Below(ps, hi):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+a, 0n}, +rest} Tuple{s, _}:
      K.ff(Below(rest, hi), s)
    case Con{Sp.Spot{+a, 1n+(+n)}, +rest} Tuple{_, Tuple{+e, t}}:
      (K.le.trans(1n+a, Nat.add(1n+n, a), hi, L.le.up(n, a), e), below.up(rest, a, hi, K.le.trans(a, Nat.add(1n+n, a), hi, L.le.up(1n+n, a), e), fit.below(rest, lo, a, t)))

def fit.once(ps: Spots(), +lo: Nat, +hi: Nat, h: Sp.Spots.fit(ps, lo, hi)) -> Once(ps):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+a, 0n}, +rest} Tuple{s, _}:
      K.ff(Once(rest), s)
    case Con{Sp.Spot{+a, 1n+(+n)}, +rest} Tuple{_, Tuple{_, +t}}:
      (fit.below(rest, lo, a, t), fit.once(rest, lo, a, t))

def below.app(ps: Spots(), +qs: Spots(), +c: Nat, h: Below(ps, c), g: Below(qs, c)) -> Below(Kp.app(ps, qs), c):
  match ps h:
    case Nil{} _:
      g
    case Con{Sp.Spot{_, 0n}, +rest} e:
      below.app(rest, qs, c, e, g)
    case Con{Sp.Spot{_, 1n+_}, +rest} Tuple{e, t}:
      (e, below.app(rest, qs, c, t, g))

def fit.app(ps: Spots(), +qs: Spots(), +lo: Nat, +hi: Nat, h: Sp.Spots.fit(ps, lo, hi), +b: Below(qs, lo), +o: Once(qs)) -> Once(Kp.app(ps, qs)):
  match ps h:
    case Nil{} _:
      o
    case Con{Sp.Spot{+a, 0n}, +rest} Tuple{s, _}:
      K.ff(Once(Kp.app(rest, qs)), s)
    case Con{Sp.Spot{+a, 1n+(+n)}, +rest} Tuple{_, Tuple{_, +t}}:
      (below.app(rest, qs, a, fit.below(rest, lo, a, t), below.up(qs, lo, a, Wr.fit.le(rest, lo, a, t), b)), fit.app(rest, qs, lo, a, t, b, o))

def aged.below(ps: Spots(), +lo: Nat, +hi: Nat, +b: Nat, h: Sp.Spots.aged(ps, lo, hi, b)) -> Below(ps, hi):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+a, 0n}, +rest} Tuple{_, Tuple{+e, t}}:
      below.up(rest, a, hi, e, fit.below(rest, lo, a, t))
    case Con{Sp.Spot{+a, 1n+(+n)}, +rest} Tuple{+e, t}:
      (K.le.trans(1n+a, Nat.add(1n+n, a), hi, L.le.up(n, a), e), below.up(rest, a, hi, K.le.trans(a, Nat.add(1n+n, a), hi, L.le.up(1n+n, a), e), aged.below(rest, lo, a, b, t)))

# the cells of the old space, then those of the nursery before it
def aged.app(ps: Spots(), +qs: Spots(), +lo: Nat, +hi: Nat, +b: Nat, h: Sp.Spots.aged(ps, lo, hi, b), +be: Below(qs, lo), +o: Once(qs)) -> Once(Kp.app(ps, qs)):
  match ps h:
    case Nil{} _:
      o
    case Con{Sp.Spot{+a, 0n}, +rest} Tuple{_, Tuple{_, t}}:
      fit.app(rest, qs, lo, a, t, be, o)
    case Con{Sp.Spot{+a, 1n+(+n)}, +rest} Tuple{_, +t}:
      (below.app(rest, qs, a, aged.below(rest, lo, a, b, t), below.up(qs, lo, a, Wr.aged.le(rest, lo, a, b, t), be)), aged.app(rest, qs, lo, a, b, t, be, o))

def and.miss(-a: Bool, +b: Bool, e: {a == False{} : Bool}) -> {(a && b) == False{} : Bool}:
  %Equal.sym(Bool, a, False{}, e) : {(_ && b) == False{} : Bool}
  {==}

def is.miss(+a: Nat, +n: Nat, +b: Nat, +k: Nat, +lt: Sp.Le(1n+b, a)) -> {Is(Sp.Spot{a, n}, b, k) == False{} : Bool}:
  and.miss(Nat.is_eq(a, b), Nat.is_eq(n, k), M.ne.gt(a, b, lt))

def hit.miss(+hs: Spots(), +a: Nat, +n: Nat, +b: Nat, +k: Nat, +lt: Sp.Le(1n+b, a)) -> {Hit(Con{Sp.Spot{a, n}, hs}, b, k) == Hit(hs, b, k) : Bool}:
  %Equal.sym(Bool, Is(Sp.Spot{a, n}, b, k), False{}, is.miss(a, n, b, k, lt)) : {Bool.or(_, Hit(hs, b, k)) == Hit(hs, b, k) : Bool}
  {==}

# a cell past all of them picks none
def picked.miss(ps: Spots(), +hs: Spots(), +a: Nat, +n: Nat, h: Below(ps, a)) -> {Picked(ps, Con{Sp.Spot{a, n}, hs}) == Picked(ps, hs) : Spots()}:
  match ps h:
    case Nil{} _:
      {==}
    case Con{Sp.Spot{+b, 0n}, +rest} g:
      Equal.cong(Spots(), Spots(), qs => Con{Sp.Spot{b, 0n}, qs}, Picked(rest, Con{Sp.Spot{a, n}, hs}), Picked(rest, hs), picked.miss(rest, hs, a, n, g))
    case Con{Sp.Spot{+b, 1n+(+k)}, +rest} Tuple{e, t}:
      K.cong2(Bool, Spots(), Spots(), c => qs => Picked.if(c, b, k, qs), Hit(Con{Sp.Spot{a, n}, hs}, b, 1n+k), Hit(hs, b, 1n+k), Picked(rest, Con{Sp.Spot{a, n}, hs}), Picked(rest, hs), hit.miss(hs, a, n, b, 1n+k, e), picked.miss(rest, hs, a, n, t))

def size.if(b: Bool, +a: Nat, +n: Nat, +ps: Spots()) -> Sp.And(Sp.Le(Mk.Size(ps), Mk.Size(Picked.if(b, a, n, ps))), Sp.Le(Mk.Size(Picked.if(b, a, n, ps)), Nat.add(1n+n, Mk.Size(ps)))):
  match b:
    case True{}:
      (L.le.up(1n+n, Mk.Size(ps)), K.le.refl(Nat.add(1n+n, Mk.Size(ps))))
    case False{}:
      (K.le.refl(Mk.Size(ps)), L.le.up(1n+n, Mk.Size(ps)))

def size.both(b: Bool, +a: Nat, +k: Nat, +ps: Spots(), +qs: Spots(), +n: Nat, +h: Sp.Le(Mk.Size(ps), Nat.add(n, Mk.Size(qs)))) -> Sp.Le(Mk.Size(Picked.if(b, a, k, ps)), Nat.add(n, Mk.Size(Picked.if(b, a, k, qs)))):
  match b:
    case True{}:
      +p = Mk.Size(ps)
      +q = Mk.Size(qs)
      L.lin([p, q, n, k], L.P{L.P{L.C{1n}, L.V{3n}}, L.V{0n}}, L.P{L.V{2n}, L.P{L.P{L.C{1n}, L.V{3n}}, L.V{1n}}}, [L.F{L.V{0n}, L.P{L.V{2n}, L.V{1n}}}], (h, Unit{}), {==})
    case False{}:
      h

# one cell more to pick, for a list that has b before all of rest
def size.step(c: Bool, +hs: Spots(), +a: Nat, +n: Nat, +b: Nat, +k: Nat, +rest: Spots(), +e: {Is(Sp.Spot{a, n}, b, 1n+k) == c : Bool}, +be: Below(rest, b), +ih: Sp.Le(Mk.Size(Picked(rest, Con{Sp.Spot{a, n}, hs})), Nat.add(n, Mk.Size(Picked(rest, hs))))) ->
  Sp.Le(Mk.Size(Picked.if(Bool.or(c, Hit(hs, b, 1n+k)), b, k, Picked(rest, Con{Sp.Spot{a, n}, hs}))), Nat.add(n, Mk.Size(Picked.if(Hit(hs, b, 1n+k), b, k, Picked(rest, hs))))):
  match c:
    case False{}:
      size.both(Hit(hs, b, 1n+k), b, k, Picked(rest, Con{Sp.Spot{a, n}, hs}), Picked(rest, hs), n, ih)
    case True{}:
      +ea = {K.eq.nat(a, b, K.and.l(Nat.is_eq(a, b), Nat.is_eq(n, 1n+k), e)) : {a == b : Nat}}
      +en = {K.eq.nat(n, 1n+k, K.and.r(Nat.is_eq(a, b), Nat.is_eq(n, 1n+k), e)) : {n == 1n+k : Nat}}
      +same = {picked.miss(rest, hs, a, n, (%Equal.sym(Nat, a, b, ea) : Below(rest, _); be)) : {Picked(rest, Con{Sp.Spot{a, n}, hs}) == Picked(rest, hs) : Spots()}}
      +s = Mk.Size(Picked(rest, hs))
      +two = {size.if(Hit(hs, b, 1n+k), b, k, Picked(rest, hs)) : Sp.And(Sp.Le(s, Mk.Size(Picked.if(Hit(hs, b, 1n+k), b, k, Picked(rest, hs)))), Sp.Le(Mk.Size(Picked.if(Hit(hs, b, 1n+k), b, k, Picked(rest, hs))), Nat.add(1n+k, s)))}
      %Equal.sym(Spots(), Picked(rest, Con{Sp.Spot{a, n}, hs}), Picked(rest, hs), same) : Sp.Le(Nat.add(1n+k, Mk.Size(_)), Nat.add(n, Mk.Size(Picked.if(Hit(hs, b, 1n+k), b, k, Picked(rest, hs)))))
      %en : Sp.Le(Nat.add(_, s), Nat.add(n, Mk.Size(Picked.if(Hit(hs, b, 1n+k), b, k, Picked(rest, hs)))))
      K.le.mono(n, s, Mk.Size(Picked.if(Hit(hs, b, 1n+k), b, k, Picked(rest, hs))), L.fst(Sp.Le(s, Mk.Size(Picked.if(Hit(hs, b, 1n+k), b, k, Picked(rest, hs)))), Sp.Le(Mk.Size(Picked.if(Hit(hs, b, 1n+k), b, k, Picked(rest, hs))), Nat.add(1n+k, s)), two))

def size.more(ps: Spots(), +hs: Spots(), +a: Nat, +n: Nat, h: Once(ps)) -> Sp.Le(Mk.Size(Picked(ps, Con{Sp.Spot{a, n}, hs})), Nat.add(n, Mk.Size(Picked(ps, hs)))):
  match ps h:
    case Nil{} _:
      K.le.of_zero(Nat.add(n, 0n))
    case Con{Sp.Spot{_, 0n}, +rest} g:
      size.more(rest, hs, a, n, g)
    case Con{Sp.Spot{+b, 1n+(+k)}, +rest} Tuple{be, t}:
      size.step(Is(Sp.Spot{a, n}, b, 1n+k), hs, a, n, b, k, rest, {==}, be, size.more(rest, hs, a, n, t))

def size.none(ps: Spots()) -> {Mk.Size(Picked(ps, Nil{})) == 0n : Nat}:
  match ps:
    case Nil{}:
      {==}
    case Con{Sp.Spot{_, 0n}, +rest}:
      size.none(rest)
    case Con{Sp.Spot{_, 1n+_}, +rest}:
      size.none(rest)

def picked.size(+ps: Spots(), hs: Spots(), +o: Once(ps)) -> Sp.Le(Mk.Size(Picked(ps, hs)), Mk.Size(hs)):
  match hs:
    case Nil{}:
      L.le.eq(Mk.Size(Picked(ps, Nil{})), 0n, size.none(ps))
    case Con{Sp.Spot{+a, +n}, +rest}:
      K.le.trans(Mk.Size(Picked(ps, Con{Sp.Spot{a, n}, rest})), Nat.add(n, Mk.Size(Picked(ps, rest))), Nat.add(n, Mk.Size(rest)), size.more(ps, rest, a, n, o), K.le.mono(n, Mk.Size(Picked(ps, rest)), Mk.Size(rest), picked.size(ps, rest, o)))

def app.if(b: Bool, +a: Nat, +n: Nat, +ps: Spots(), +qs: Spots()) -> {Kp.app(Picked.if(b, a, n, ps), qs) == Picked.if(b, a, n, Kp.app(ps, qs)) : Spots()}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def picked.app(ps: Spots(), +qs: Spots(), +hs: Spots()) -> {Kp.app(Picked(ps, hs), Picked(qs, hs)) == Picked(Kp.app(ps, qs), hs) : Spots()}:
  match ps:
    case Nil{}:
      {==}
    case Con{Sp.Spot{+a, 0n}, +rest}:
      Equal.cong(Spots(), Spots(), xs => Con{Sp.Spot{a, 0n}, xs}, Kp.app(Picked(rest, hs), Picked(qs, hs)), Picked(Kp.app(rest, qs), hs), picked.app(rest, qs, hs))
    case Con{Sp.Spot{+a, 1n+(+n)}, +rest}:
      +b = Hit(hs, a, 1n+n)
      Equal.trans(Spots(), Kp.app(Picked.if(b, a, n, Picked(rest, hs)), Picked(qs, hs)), Picked.if(b, a, n, Kp.app(Picked(rest, hs), Picked(qs, hs))), Picked.if(b, a, n, Picked(Kp.app(rest, qs), hs)), app.if(b, a, n, Picked(rest, hs), Picked(qs, hs)),
        Equal.cong(Spots(), Spots(), xs => Picked.if(b, a, n, xs), Kp.app(Picked(rest, hs), Picked(qs, hs)), Picked(Kp.app(rest, qs), hs), picked.app(rest, qs, hs)))

# LEMMA: the cells of a nursery and of the old space behind it, among hs, have no more words than hs
def picked.both(+new: Spots(), +old: Spots(), +hs: Spots(), +st: Nat, +hp: Nat, +o: Nat, +top: Nat, +b: Nat, +fn: Sp.Spots.fit(new, st, hp), +fo: Sp.Spots.aged(old, o, top, b), +le: Sp.Le(hp, o)) -> Sp.Le(Nat.add(Mk.Size(Picked(new, hs)), Mk.Size(Picked(old, hs))), Mk.Size(hs)):
  +once = {aged.app(old, new, o, top, b, fo, below.up(new, hp, o, le, fit.below(new, st, hp, fn)), fit.once(new, st, hp, fn)) : Once(Kp.app(old, new))}
  %K.add.comm(Mk.Size(Picked(old, hs)), Mk.Size(Picked(new, hs))) : Sp.Le(_, Mk.Size(hs))
  %Yo.size.app(Picked(old, hs), Picked(new, hs)) : Sp.Le(_, Mk.Size(hs))
  %Equal.sym(Spots(), Kp.app(Picked(old, hs), Picked(new, hs)), Picked(Kp.app(old, new), hs), picked.app(old, new, hs)) : Sp.Le(Mk.Size(_), Mk.Size(hs))
  picked.size(Kp.app(old, new), hs, once)
