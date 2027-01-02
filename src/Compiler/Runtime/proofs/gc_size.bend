# collector: the words of a new cell
# ==================================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_head.bend as Hd
import ../../Spirv/Link/proofs/terms.bend as Te

# Native's test of a new cell, for each first word
# ------------------------------------------------

# Words that hold trees
# ---------------------

# such a word is no none, no address of the host and no bytes
def leaf.plain(-v: Nt.Wd, -w: Nt.Wd, h: Sp.And({v == w : Nt.Wd}, K.Yes(Sp.Wd.is_plain(w)))) -> K.Yes(Sp.Wd.is_plain(w)):
  (_, p) = h
  p

def held.flagged(x: Sp.Tree, -m: List<&2, Nt.Wd>, -new: List<&2, Sp.Spot>, -old: List<&2, Sp.Spot>, w: Nt.Wd, h: Sp.Holds(x, m, new, old, w)) -> K.Yes(Nt.Wd.is_flagged(w)):
  match x w:
    case Sp.Tree.leaf{+v} Nt.Wd.none{}:
      K.ff(K.Yes(False{}), leaf.plain(v, w, h))
    case Sp.Tree.leaf{+v} Nt.Wd.slot{+a, +n}:
      K.ff(K.Yes(False{}), leaf.plain(v, w, h))
    case Sp.Tree.leaf{+v} Nt.Wd.raw{+b}:
      K.ff(K.Yes(False{}), leaf.plain(v, w, h))
    case Sp.Tree.cell{_, _, _} Nt.Wd.none{}:
      match h:
    case Sp.Tree.cell{_, _, _} Nt.Wd.slot{_, _}:
      match h:
    case Sp.Tree.cell{_, _, _} Nt.Wd.raw{_}:
      match h:
    case Sp.Tree.nil{} _:
      match h:
    case Sp.Tree.con{_, _} _:
      match h:
    case _ Nt.Wd.ptr{_, _, _, _}:
      {==}
    case _ Nt.Wd.ctor{_}:
      {==}
    case _ Nt.Wd.odd{_}:
      {==}
    case _ Nt.Wd.lab{_}:
      {==}
    case _ Nt.Wd.rfl{}:
      {==}
    case _ Nt.Wd.opq{}:
      {==}
    case _ Nt.Wd.nil{}:
      {==}
    case _ Nt.Wd.nat{_}:
      {==}
    case _ Nt.Wd.word{_, _}:
      {==}
    case _ Nt.Wd.u32{_}:
      {==}
    case _ Nt.Wd.fun{_}:
      {==}
    case _ Nt.Wd.exp{_}:
      {==}
    case _ Nt.Wd.hdr{_, _}:
      {==}
    case _ Nt.Wd.fwd{_}:
      {==}
    case _ Nt.Wd.adr{_}:
      {==}
    case _ Nt.Wd.num{_}:
      {==}
    case Sp.Tree.cell{_, _, _} Nt.Wd.flat{_, _}:
      match h:
    case Sp.Tree.leaf{+v} Nt.Wd.flat{+ws, +pg}:
      K.ff(K.Yes(False{}), leaf.plain(v, w, h))
    case _ Nt.Wd.arr{_, _, _, _}:
      {==}

def all.flagged(xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, ws: List<&2, Nt.Wd>, h: Sp.Holds.all(xs, m, new, old, ws)) ->
  K.Yes(Nt.Wd.all_flagged(ws)):
  match xs ws h:
    case _ Nil{} _:
      {==}
    case Sp.Tree.con{+x, +rest} Con{+w, +more} Tuple{g, t}:
      K.and.i(Nt.Wd.is_flagged(w), Nt.Wd.all_flagged(more), held.flagged(x, m, new, old, w, g), all.flagged(rest, m, new, old, more, t))
    case Sp.Tree.nil{} Con{_, _} h0:
      match h0:
    case Sp.Tree.leaf{_} Con{_, _} h0:
      match h0:
    case Sp.Tree.cell{_, _, _} Con{_, _} h0:
      match h0:

# Shapes
# ------

# the words after a header, and what it says
def Headed(+ws: List<&2, Nt.Wd>, +m: Nat, +f: Nt.Fn, +rest: List<&2, Nt.Wd>) -> Data:
  Sp.And({ws == Con{Nt.Wd.hdr{m, f}, rest} : List<&2, Nt.Wd>}, Hp.Head.shape(Con{Nt.Wd.hdr{m, f}, rest}))

def head.inv(ws: List<&2, Nt.Wd>, h: Hp.Head.shape(ws)) -> Hp.Ex(Nat, m => Hp.Ex(Nt.Fn, f => Hp.Ex(List<&2, Nt.Wd>, rest => Headed(ws, m, f, rest)))):
  match ws h:
    case Con{Nt.Wd.hdr{+m, +f}, +rest} h0:
      (m, (f, (rest, ({==}, h0))))
    case Nil{} h0:
      match h0:
    case Con{Nt.Wd.ptr{_, _, _, _}, _} h0:
      match h0:
    case Con{Nt.Wd.ctor{_}, _} h0:
      match h0:
    case Con{Nt.Wd.odd{_}, _} h0:
      match h0:
    case Con{Nt.Wd.lab{_}, _} h0:
      match h0:
    case Con{Nt.Wd.rfl{}, _} h0:
      match h0:
    case Con{Nt.Wd.opq{}, _} h0:
      match h0:
    case Con{Nt.Wd.nil{}, _} h0:
      match h0:
    case Con{Nt.Wd.nat{_}, _} h0:
      match h0:
    case Con{Nt.Wd.word{_, _}, _} h0:
      match h0:
    case Con{Nt.Wd.u32{_}, _} h0:
      match h0:
    case Con{Nt.Wd.fun{_}, _} h0:
      match h0:
    case Con{Nt.Wd.exp{_}, _} h0:
      match h0:
    case Con{Nt.Wd.none{}, _} h0:
      match h0:
    case Con{Nt.Wd.fwd{_}, _} h0:
      match h0:
    case Con{Nt.Wd.adr{_}, _} h0:
      match h0:
    case Con{Nt.Wd.num{_}, _} h0:
      match h0:
    case Con{Nt.Wd.slot{_, _}, _} h0:
      match h0:
    case Con{Nt.Wd.raw{_}, _} h0:
      match h0:
    case Con{Nt.Wd.flat{_, _}, _} h0:
      match h0:
    case Con{Nt.Wd.arr{_, _, _, _}, _} h0:
      match h0:

# a cell of the kind t, whose first word is w, has n words, one at least
def Sized(+t: Nt.Cell, +n: Nat, +w: Nt.Wd) -> Data:
  Sp.And(Sp.Le(1n, n), {Nt.Op.size.of(t, w) == Some{Nt.Wd.num{n}} : Maybe<&2, Nt.Wd>})

def first(ws: List<&2, Nt.Wd>) -> Nt.Wd:
  Nt.Mem.get(ws, 0n)

def len(ws: List<&2, Nt.Wd>) -> Nat:
  List.length(&2, Nt.Wd, ws)

# the size of a cell with no header does not depend on its first word, but Bend asks for it

def size.ctor(+k: List<&2, Word(8n)>, +m: Nat, w: Nt.Wd) -> {Nt.Op.size.of(Nt.Cell.ctor{k, m}, w) == Some{Nt.Wd.num{m}} : Maybe<&2, Nt.Wd>}:
  match w:
    case Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.num{_}:
      {==}
    case Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _}:
      {==}

def two.size(-t: Nt.Cell, +n: Nat, -w: Nt.Wd, e: {n == 2n : Nat}, h: {Nt.Op.size.of(t, w) == Some{Nt.Wd.num{2n}} : Maybe<&2, Nt.Wd>}) -> Sized(t, n, w):
  %Equal.sym(Nat, n, 2n, e) : Sized(t, _, w)
  ({==}, h)

# the size of a cell whose header says it. t: a function, a thunk or a frame
def head.size(+t: Nt.Cell, -ws: List<&2, Nt.Wd>, c: @+m: Nat -> @+f: Nt.Fn -> {Nt.Op.size.of(t, Nt.Wd.hdr{m, f}) == Some{Nt.Wd.num{m}} : Maybe<&2, Nt.Wd>},
  h: Hp.Ex(Nat, m => Hp.Ex(Nt.Fn, f => Hp.Ex(List<&2, Nt.Wd>, rest => Headed(ws, m, f, rest))))) -> Sized(t, len(ws), first(ws)):
  (+m, (+f, (+rest, (e, (+g, (_, _)))))) = h
  %Equal.sym(List<&2, Nt.Wd>, ws, Con{Nt.Wd.hdr{m, f}, rest}, e) : Sized(t, len(_), first(_))
  (K.le.of_zero(len(rest)), (%g : {Nt.Op.size.of(t, Nt.Wd.hdr{m, f}) == Some{Nt.Wd.num{_}} : Maybe<&2, Nt.Wd>}; c(m, f) : {Nt.Op.size.of(t, Nt.Wd.hdr{m, f}) == Some{Nt.Wd.num{1n+len(rest)}} : Maybe<&2, Nt.Wd>}))

def shape.size(t: Nt.Cell, +ws: List<&2, Nt.Wd>, h: Hp.Cell.shape(t, ws)) -> Sized(t, len(ws), first(ws)):
  match t:
    case Nt.Cell.ctor{+k, +m}:
      (e, (le, _)) = h
      -t1 = Nt.Op.size.of(Nt.Cell.ctor{k, m}, first(ws))
      (le, (%e : {t1 == Some{Nt.Wd.num{_}} : Maybe<&2, Nt.Wd>}; size.ctor(k, m, first(ws))
        : {t1 == Some{Nt.Wd.num{len(ws)}} : Maybe<&2, Nt.Wd>}))
    case Nt.Cell.pair{+q}:
      two.size(t, len(ws), first(ws), h, {\{Nt.Wd.ptr: _ => _ => _ => _ => {==}; \{Nt.Wd.ctor: _ => {==}; \{Nt.Wd.odd: _ => {==}; \{Nt.Wd.lab: _ => {==}; \{Nt.Wd.rfl: {==}; \{Nt.Wd.opq: {==}; \{Nt.Wd.nil: {==}; \{Nt.Wd.nat: _ => {==}; \{Nt.Wd.word: _ => _ => {==}; \{Nt.Wd.u32: _ => {==}; \{Nt.Wd.fun: _ => {==}; \{Nt.Wd.exp: _ => {==}; \{Nt.Wd.none: {==}; \{Nt.Wd.hdr: _ => _ => {==}; \{Nt.Wd.fwd: _ => {==}; \{Nt.Wd.adr: _ => {==}; \{Nt.Wd.num: _ => {==}; \{Nt.Wd.slot: _ => _ => {==}; \{Nt.Wd.raw: _ => {==}; \{Nt.Wd.flat: _ => _ => {==}; \{Nt.Wd.arr: _ => _ => _ => _ => {==}; \{}}}}}}}}}}}}}}}}}}}}}} : @w2: Nt.Wd -> {Nt.Op.size.of(Nt.Cell.pair{q}, w2) == Some{Nt.Wd.num{2n}} : Maybe<&2, Nt.Wd>}}(first(ws)))
    case Nt.Cell.con{}:
      two.size(t, len(ws), first(ws), h, {\{Nt.Wd.ptr: _ => _ => _ => _ => {==}; \{Nt.Wd.ctor: _ => {==}; \{Nt.Wd.odd: _ => {==}; \{Nt.Wd.lab: _ => {==}; \{Nt.Wd.rfl: {==}; \{Nt.Wd.opq: {==}; \{Nt.Wd.nil: {==}; \{Nt.Wd.nat: _ => {==}; \{Nt.Wd.word: _ => _ => {==}; \{Nt.Wd.u32: _ => {==}; \{Nt.Wd.fun: _ => {==}; \{Nt.Wd.exp: _ => {==}; \{Nt.Wd.none: {==}; \{Nt.Wd.hdr: _ => _ => {==}; \{Nt.Wd.fwd: _ => {==}; \{Nt.Wd.adr: _ => {==}; \{Nt.Wd.num: _ => {==}; \{Nt.Wd.slot: _ => _ => {==}; \{Nt.Wd.raw: _ => {==}; \{Nt.Wd.flat: _ => _ => {==}; \{Nt.Wd.arr: _ => _ => _ => _ => {==}; \{}}}}}}}}}}}}}}}}}}}}}} : @w3: Nt.Wd -> {Nt.Op.size.of(Nt.Cell.con{}, w3) == Some{Nt.Wd.num{2n}} : Maybe<&2, Nt.Wd>}}(first(ws)))
    case Nt.Cell.fun{}:
      head.size(t, ws, m => f => {==}, head.inv(ws, h))
    case Nt.Cell.exp{}:
      head.size(t, ws, m => f => {==}, head.inv(ws, h))
    case Nt.Cell.frame{}:
      head.size(t, ws, m => f => {==}, head.inv(ws, h))

def lt.bool(+a: Nat, +b: Nat, h: Sp.Le(1n+a, b)) -> K.Yes(Nat.is_lt(a, b)):
  K.le.lt(a, b, h)

def head.test(+t: Nt.Cell, -ws: List<&2, Nt.Wd>, c: @+m: Nat -> @+f: Nt.Fn -> @+rest: List<&2, Nt.Wd> ->
    {Nt.Cell.fits(t, m, Con{Nt.Wd.hdr{m, f}, rest}) == Bool.and(Bool.and(Nat.is_eq(m, m), Nat.is_lt(1n, m)), Nat.is_le(m, Nt.Cell.limit())) : Bool},
  h: Hp.Ex(Nat, m => Hp.Ex(Nt.Fn, f => Hp.Ex(List<&2, Nt.Wd>, rest => Headed(ws, m, f, rest))))) -> K.Yes(Nt.Cell.fits(t, len(ws), ws)):
  (+m, (+f, (+rest, (e, (g, (+a, b)))))) = h
  -t1 = Bool.and(Nat.is_eq(m, m), Nat.is_lt(1n, m))
  %Equal.sym(List<&2, Nt.Wd>, ws, Con{Nt.Wd.hdr{m, f}, rest}, e) : K.Yes(Nt.Cell.fits(t, len(_), _))
  %g : K.Yes(Nt.Cell.fits(t, _, Con{Nt.Wd.hdr{m, f}, rest}))
  %Equal.sym(Bool, Nt.Cell.fits(t, m, Con{Nt.Wd.hdr{m, f}, rest}), Bool.and(t1, Nat.is_le(m, Nt.Cell.limit())), c(m, f, rest)) : K.Yes(_)
  K.and.i(t1, Nat.is_le(m, Nt.Cell.limit()), K.and.i(Nat.is_eq(m, m), Nat.is_lt(1n, m), K.eq.refl(m), lt.bool(1n, m, a)), b)

# words of the right number, which hold trees, are those of a cell
def shape.fits(t: Nt.Cell, ws: List<&2, Nt.Wd>, +h: K.Yes(Nt.Wd.all_flagged(ws)), +s: Hp.Cell.shape(t, ws)) -> K.Yes(Nt.Cell.fits(t, len(ws), ws)):
  match t ws:
    case Nt.Cell.ctor{+k, +m} Nil{}:
      (_, (le, _)) = s
      K.ff(K.Yes(Nt.Cell.fits(Nt.Cell.ctor{k, m}, 0n, ws)), le)
    case Nt.Cell.ctor{+k, +m} Con{+w, +rest}:
      (e, (_, le)) = s
      +n2 = len(Con{w, rest})
      +a = Nat.is_eq(m, n2)
      +b = Nat.is_lt(0n, n2)
      +c = Nat.is_lt(n2, 16n)
      +d = Nt.Wd.all_flagged(Con{w, rest})
      %Equal.sym(Bool, Nt.Cell.fits(Nt.Cell.ctor{k, m}, n2, Con{w, rest}), Bool.and(Bool.and(Bool.and(a, b), c), d), {\{Nt.Wd.ptr: _ => _ => _ => _ => {==}; \{Nt.Wd.ctor: _ => {==}; \{Nt.Wd.odd: _ => {==}; \{Nt.Wd.lab: _ => {==}; \{Nt.Wd.rfl: {==}; \{Nt.Wd.opq: {==}; \{Nt.Wd.nil: {==}; \{Nt.Wd.nat: _ => {==}; \{Nt.Wd.word: _ => _ => {==}; \{Nt.Wd.u32: _ => {==}; \{Nt.Wd.fun: _ => {==}; \{Nt.Wd.exp: _ => {==}; \{Nt.Wd.none: {==}; \{Nt.Wd.hdr: _ => _ => {==}; \{Nt.Wd.fwd: _ => {==}; \{Nt.Wd.adr: _ => {==}; \{Nt.Wd.num: _ => {==}; \{Nt.Wd.slot: _ => _ => {==}; \{Nt.Wd.raw: _ => {==}; \{Nt.Wd.flat: _ => _ => {==}; \{Nt.Wd.arr: _ => _ => _ => _ => {==}; \{}}}}}}}}}}}}}}}}}}}}}} : @w22: Nt.Wd -> {Nt.Cell.fits(Nt.Cell.ctor{k, m}, n2, Con{w22, rest}) == Bool.and(Te.and.of2(m, n2), Nt.Wd.all_flagged(Con{w22, rest})) : Bool}}(w)) : K.Yes(_)
      K.and.i(Bool.and(Bool.and(a, b), c), d, K.and.i(Bool.and(a, b), c, K.and.i(a, b, K.eq.bool(m, n2, e), {==}), lt.bool(n2, 16n, le)), h)
    case Nt.Cell.pair{+q} Nil{}:
      K.zero.succ(K.Yes(Nt.Cell.fits(t, 0n, ws)), 1n, s)
    case Nt.Cell.pair{+q} Con{+w, +rest}:
      -t1 = Nt.Wd.all_flagged(Con{w, rest})
      {\{Bk.Quan.Q0: (+n = len(Con{w, rest}); %Equal.sym(Bool, Nt.Cell.fits(Nt.Cell.pair{Bk.Quan.Q0{}}, n, Con{w, rest}), Te.and.of3(n, rest), {\{Nt.Wd.ptr: _ => _ => _ => _ => {==}; \{Nt.Wd.ctor: _ => {==}; \{Nt.Wd.odd: _ => {==}; \{Nt.Wd.lab: _ => {==}; \{Nt.Wd.rfl: {==}; \{Nt.Wd.opq: {==}; \{Nt.Wd.nil: {==}; \{Nt.Wd.nat: _ => {==}; \{Nt.Wd.word: _ => _ => {==}; \{Nt.Wd.u32: _ => {==}; \{Nt.Wd.fun: _ => {==}; \{Nt.Wd.exp: _ => {==}; \{Nt.Wd.none: {==}; \{Nt.Wd.hdr: _ => _ => {==}; \{Nt.Wd.fwd: _ => {==}; \{Nt.Wd.adr: _ => {==}; \{Nt.Wd.num: _ => {==}; \{Nt.Wd.slot: _ => _ => {==}; \{Nt.Wd.raw: _ => {==}; \{Nt.Wd.flat: _ => _ => {==}; \{Nt.Wd.arr: _ => _ => _ => _ => {==}; \{}}}}}}}}}}}}}}}}}}}}}} : @w2: Nt.Wd -> {Nt.Cell.fits(Nt.Cell.pair{Bk.Quan.Q0{}}, n, Con{w2, rest}) == Te.and.of3(n, rest) : Bool}}(w)) : K.Yes(_); K.and.i(Nat.is_eq(n, 2n), Nt.Wd.all_flagged(rest), K.eq.bool(n, 2n, s), K.and.r(Nt.Wd.is_flagged(w), Nt.Wd.all_flagged(rest), h))); \{Bk.Quan.Q1: (+n = len(Con{w, rest}); %Equal.sym(Bool, Nt.Cell.fits(Nt.Cell.pair{Bk.Quan.Q1{}}, n, Con{w, rest}), Bool.and(Nat.is_eq(n, 2n), t1), {\{Nt.Wd.ptr: _ => _ => _ => _ => {==}; \{Nt.Wd.ctor: _ => {==}; \{Nt.Wd.odd: _ => {==}; \{Nt.Wd.lab: _ => {==}; \{Nt.Wd.rfl: {==}; \{Nt.Wd.opq: {==}; \{Nt.Wd.nil: {==}; \{Nt.Wd.nat: _ => {==}; \{Nt.Wd.word: _ => _ => {==}; \{Nt.Wd.u32: _ => {==}; \{Nt.Wd.fun: _ => {==}; \{Nt.Wd.exp: _ => {==}; \{Nt.Wd.none: {==}; \{Nt.Wd.hdr: _ => _ => {==}; \{Nt.Wd.fwd: _ => {==}; \{Nt.Wd.adr: _ => {==}; \{Nt.Wd.num: _ => {==}; \{Nt.Wd.slot: _ => _ => {==}; \{Nt.Wd.raw: _ => {==}; \{Nt.Wd.flat: _ => _ => {==}; \{Nt.Wd.arr: _ => _ => _ => _ => {==}; \{}}}}}}}}}}}}}}}}}}}}}} : @w3: Nt.Wd -> {Nt.Cell.fits(Nt.Cell.pair{Bk.Quan.Q1{}}, n, Con{w3, rest}) == Bool.and(Nat.is_eq(n, 2n), Nt.Wd.all_flagged(Con{w3, rest})) : Bool}}(w)) : K.Yes(_); K.and.i(Nat.is_eq(n, 2n), t1, K.eq.bool(n, 2n, s), h)); \{Bk.Quan.Q2: (+n = len(Con{w, rest}); %Equal.sym(Bool, Nt.Cell.fits(Nt.Cell.pair{Bk.Quan.Q2{}}, n, Con{w, rest}), Bool.and(Nat.is_eq(n, 2n), t1), {\{Nt.Wd.ptr: _ => _ => _ => _ => {==}; \{Nt.Wd.ctor: _ => {==}; \{Nt.Wd.odd: _ => {==}; \{Nt.Wd.lab: _ => {==}; \{Nt.Wd.rfl: {==}; \{Nt.Wd.opq: {==}; \{Nt.Wd.nil: {==}; \{Nt.Wd.nat: _ => {==}; \{Nt.Wd.word: _ => _ => {==}; \{Nt.Wd.u32: _ => {==}; \{Nt.Wd.fun: _ => {==}; \{Nt.Wd.exp: _ => {==}; \{Nt.Wd.none: {==}; \{Nt.Wd.hdr: _ => _ => {==}; \{Nt.Wd.fwd: _ => {==}; \{Nt.Wd.adr: _ => {==}; \{Nt.Wd.num: _ => {==}; \{Nt.Wd.slot: _ => _ => {==}; \{Nt.Wd.raw: _ => {==}; \{Nt.Wd.flat: _ => _ => {==}; \{Nt.Wd.arr: _ => _ => _ => _ => {==}; \{}}}}}}}}}}}}}}}}}}}}}} : @w4: Nt.Wd -> {Nt.Cell.fits(Nt.Cell.pair{Bk.Quan.Q2{}}, n, Con{w4, rest}) == Bool.and(Nat.is_eq(n, 2n), Nt.Wd.all_flagged(Con{w4, rest})) : Bool}}(w)) : K.Yes(_); K.and.i(Nat.is_eq(n, 2n), t1, K.eq.bool(n, 2n, s), h)); \{}}}} : @q2: Bk.Quan -> K.Yes(Nt.Cell.fits(Nt.Cell.pair{q2}, len(Con{w, rest}), Con{w, rest}))}(q)
    case Nt.Cell.con{} Nil{}:
      K.zero.succ(K.Yes(Nt.Cell.fits(t, 0n, ws)), 1n, s)
    case Nt.Cell.con{} Con{+w, +rest}:
      %Equal.sym(Bool, Nt.Cell.fits(Nt.Cell.con{}, len(Con{w, rest}), Con{w, rest}), Nat.is_eq(len(Con{w, rest}), 2n), {\{Nt.Wd.ptr: _ => _ => _ => _ => {==}; \{Nt.Wd.ctor: _ => {==}; \{Nt.Wd.odd: _ => {==}; \{Nt.Wd.lab: _ => {==}; \{Nt.Wd.rfl: {==}; \{Nt.Wd.opq: {==}; \{Nt.Wd.nil: {==}; \{Nt.Wd.nat: _ => {==}; \{Nt.Wd.word: _ => _ => {==}; \{Nt.Wd.u32: _ => {==}; \{Nt.Wd.fun: _ => {==}; \{Nt.Wd.exp: _ => {==}; \{Nt.Wd.none: {==}; \{Nt.Wd.hdr: _ => _ => {==}; \{Nt.Wd.fwd: _ => {==}; \{Nt.Wd.adr: _ => {==}; \{Nt.Wd.num: _ => {==}; \{Nt.Wd.slot: _ => _ => {==}; \{Nt.Wd.raw: _ => {==}; \{Nt.Wd.flat: _ => _ => {==}; \{Nt.Wd.arr: _ => _ => _ => _ => {==}; \{}}}}}}}}}}}}}}}}}}}}}} : @w23: Nt.Wd -> {Nt.Cell.fits(Nt.Cell.con{}, len(Con{w, rest}), Con{w23, rest}) == Nat.is_eq(len(Con{w, rest}), 2n) : Bool}}(w)) : K.Yes(_)
      K.eq.bool(len(Con{w, rest}), 2n, s)
    case Nt.Cell.fun{} +ws0:
      head.test(t, ws0, m => f => rest => (+b = Bool.and(Bool.and(Cmp.is_eq(Nat.cmp(m, m)), Nat.is_lt(1n, m)), Nat.is_le(m, Nt.Cell.limit())); %Hd.eq.cmp(m, Nat.is_lt(1n, m), Nat.is_le(m, Nt.Cell.limit())) : {Nt.Cell.fits(Nt.Cell.fun{}, m, Con{Nt.Wd.hdr{m, f}, rest}) == _ : Bool}; K.unfold.eq(Nt.Cell.fits(Nt.Cell.fun{}, m, Con{Nt.Wd.hdr{m, f}, rest}), b, e => %e : K.Unfold(Bool.not(False{}), _); K.unfold.refl(Bool.not(False{}), b))), head.inv(ws0, s))
    case Nt.Cell.exp{} +ws0:
      head.test(t, ws0, m => f => rest => (+b = Bool.and(Bool.and(Cmp.is_eq(Nat.cmp(m, m)), Nat.is_lt(1n, m)), Nat.is_le(m, Nt.Cell.limit())); %Hd.eq.cmp(m, Nat.is_lt(1n, m), Nat.is_le(m, Nt.Cell.limit())) : {Nt.Cell.fits(Nt.Cell.exp{}, m, Con{Nt.Wd.hdr{m, f}, rest}) == _ : Bool}; K.unfold.eq(Nt.Cell.fits(Nt.Cell.exp{}, m, Con{Nt.Wd.hdr{m, f}, rest}), b, e => %e : K.Unfold(Bool.not(False{}), _); K.unfold.refl(Bool.not(False{}), b))), head.inv(ws0, s))
    case Nt.Cell.frame{} +ws0:
      head.test(t, ws0, m => f => rest => (+b = Bool.and(Bool.and(Cmp.is_eq(Nat.cmp(m, m)), Nat.is_lt(1n, m)), Nat.is_le(m, Nt.Cell.limit())); %Hd.eq.cmp(m, Nat.is_lt(1n, m), Nat.is_le(m, Nt.Cell.limit())) : {Nt.Cell.fits(Nt.Cell.frame{}, m, Con{Nt.Wd.hdr{m, f}, rest}) == _ : Bool}; K.unfold.eq(Nt.Cell.fits(Nt.Cell.frame{}, m, Con{Nt.Wd.hdr{m, f}, rest}), b, e => %e : K.Unfold(Bool.not(False{}), _); K.unfold.refl(Bool.not(False{}), b))), head.inv(ws0, s))
