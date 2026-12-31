# The list of the marked pieces
# =============================
#
# The linker lists the marks below old, in some order, and then all pieces from old on. The first ones are pieces of the row,
# and each marked one is there. The others are the end of the row.

import Base
import ../../../../Shared/bittree.bend as Bt
import ../../../../Shared/ctrl.bend as Ct
import ../../../../Shared/proofs/bittree.bend as Btp
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../relocate.bend as Rl
import ./callers.bend as Cl
import ./cells_row.bend as R
import ./edit.bend as J
import ./first_slots.bend as S
import ./marks.bend as Mk
import ./marks_row.bend as Mr
import ./pieces.bend as P
import ./pieces_tree.bend as T
import ./sites.bend as Si
import ./store_state.bend as Ss

def Fs() -> Data:
  P.Fs()

def Tr() -> Data:
  Cl.Tr()

# The pieces of a row by their index
# ----------------------------------

def Finds(zs: Fs(), +all: Fs()) -> Data:
  match zs:
    case Nil{}:
      Unit
    case Con{+z, rest}:
      K.P2({Mk.Find(all, Mk.Idx(z)) == Some{z} : Si.Piece()}, Finds(rest, all))

def finds.next(zs: Fs(), +a: Nat, +x: Rl.Fragment, +all: Fs(), m: P.Numbered(zs, a), +lt: {Nat.is_lt(Mk.Idx(x), a) == True{} : Bool}, h: Finds(zs, all)) -> Finds(zs, Con{x, all}):
  match zs m h:
    case Nil{} _ _:
      Unit{}
    case Con{Rl.Fragment{+j, +w, +t, +ws}, +rest} Tuple{+q, more} Tuple{+e, others}:
      +y : Rl.Fragment = Rl.Fragment{j, w, t, ws}
      ((%Equal.sym(Bool, Nat.is_eq(j, Mk.Idx(x)), False{}, (%Equal.sym(Nat, j, a, q) : {Nat.is_eq(_, Mk.Idx(x)) == False{} : Bool}; Si.ne.gt(a, Mk.Idx(x), lt))) : {Si.Else(Si.Hits(_, x), Mk.Find(all, j)) == Some{y} : Si.Piece()}; e),
        finds.next(rest, 1n+a, x, all, more, K.lt.succ(Mk.Idx(x), a, lt), others))

def eq.self(n: Nat) -> {Nat.is_eq(n, n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+m:
      eq.self(m)

def finds.all(zs: Fs(), +i: Nat, m: P.Numbered(zs, i)) -> Finds(zs, zs):
  match zs m:
    case Nil{} _:
      Unit{}
    case Con{Rl.Fragment{+j, +w, +t, +ws}, +rest} Tuple{+q, +more}:
      +y : Rl.Fragment = Rl.Fragment{j, w, t, ws}
      ((%Equal.sym(Bool, Nat.is_eq(j, j), True{}, eq.self(j)) : {Si.Else(Si.Hits(_, y), Mk.Find(rest, j)) == Some{y} : Si.Piece()}; {==}),
        finds.next(rest, 1n+i, y, rest, more, (%Equal.sym(Nat, j, i, q) : {Nat.is_lt(_, 1n+i) == True{} : Bool}; K.lt.next(i)), finds.all(rest, 1n+i, more)))

# each piece of xs is a piece of ys, below n
def Fine(xs: Fs(), +ys: Fs(), +n: Nat) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{+x, rest}:
      K.P2(K.P2({Mk.Find(ys, Mk.Idx(x)) == Some{x} : Si.Piece()}, {Nat.is_lt(Mk.Idx(x), n) == True{} : Bool}), Fine(rest, ys, n))

# whether a piece of xs has the index i
def Hit(xs: Fs(), +i: Nat) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{x, rest}:
      Bool.or(Nat.is_eq(i, Mk.Idx(x)), Hit(rest, i))

# The mark of a piece
# -------------------

# the piece at an index of a marked row, and what is marked there
def Here(+ys: Fs(), +i: Nat, +js: Tr(), +xs: Fs(), +m0: R.Names(), +m: R.Names()) -> Data:
  Sigma<&2, &2, Rl.Fragment, y => K.P2({Mk.Find(ys, i) == Some{y} : Si.Piece()}, K.P2({Mk.Idx(y) == i : Nat}, Mk.Good(Cl.Get(js, i), xs, m0, m, None{}, y)))>

def here(ys: Fs(), d: Nat, +i: Nat, +all: Fs(), +js: Tr(), +xs: Fs(), +m0: R.Names(), +m: R.Names(), n: P.Numbered(ys, i), f: Finds(ys, all), h: Mk.Marked(ys, js, xs, m0, m, None{}), +lt: {Nat.is_lt(d, R.Len(ys)) == True{} : Bool}) -> Here(all, Nat.add(d, i), js, xs, m0, m):
  match ys d n f h:
    case Nil{} +e _ _ _:
      K.lt.zero(Here(all, Nat.add(e, i), js, xs, m0, m), e, lt)
    case Con{Rl.Fragment{+j, +w, +t, +ws}, +rest} 0n Tuple{+q, _} Tuple{+a, _} Tuple{+b, _}:
      +y : Rl.Fragment = Rl.Fragment{j, w, t, ws}
      (y, ((%q : {Mk.Find(all, _) == Some{y} : Si.Piece()}; a), (q, (%q : Mk.Good(Cl.Get(js, _), xs, m0, m, None{}, y); b))))
    case Con{Rl.Fragment{_, _, _, _}, +rest} 1n++e Tuple{_, n1} Tuple{_, f1} Tuple{_, h1}:
      %K.add.succ(e, i) : Here(all, _, js, xs, m0, m)
      here(rest, e, 1n+i, all, js, xs, m0, m, n1, f1, h1, lt)

def here.at(+ys: Fs(), +i: Nat, +js: Tr(), +xs: Fs(), +m0: R.Names(), +m: R.Names(), +n: P.Numbered(ys, 0n), +h: Mk.Marked(ys, js, xs, m0, m, None{}), +lt: {Nat.is_lt(i, R.Len(ys)) == True{} : Bool}) -> Here(ys, i, js, xs, m0, m):
  %K.add.zero(i) : Here(ys, _, js, xs, m0, m)
  here(ys, i, 0n, ys, js, xs, m0, m, n, finds.all(ys, 0n, n), h, lt)

def same.if(g: Si.Piece(), +x: Rl.Fragment, +y: Rl.Fragment, +xs: Fs(), +m0: R.Names(), +m: R.Names(), e: {g == Some{x} : Si.Piece()}, h: Mk.Good(g, xs, m0, m, None{}, y)) -> {y == x : Rl.Fragment}:
  match g h:
    case None{} _:
      K.none.some(Rl.Fragment, {y == x : Rl.Fragment}, x, e)
    case Some{+z} a:
      Equal.trans(Rl.Fragment, y, z, x, Equal.sym(Rl.Fragment, z, y, a), K.some.inj(Rl.Fragment, z, x, e))

def mark.if(+ys: Fs(), +x: Rl.Fragment, +js: Tr(), +xs: Fs(), +m0: R.Names(), +m: R.Names(), +e: {Cl.Get(js, Mk.Idx(x)) == Some{x} : Si.Piece()}, h: Here(ys, Mk.Idx(x), js, xs, m0, m)) -> {Mk.Find(ys, Mk.Idx(x)) == Some{x} : Si.Piece()}:
  match h:
    case Tuple{+y, Tuple{f, Tuple{_, g}}}:
      Equal.trans(Si.Piece(), Mk.Find(ys, Mk.Idx(x)), Some{y}, Some{x}, f, Equal.cong(Rl.Fragment, Si.Piece(), z => Some{z}, y, x, same.if(Cl.Get(js, Mk.Idx(x)), x, y, xs, m0, m, e, g)))

# FACT: a mark is the piece of its index
def mark.is(+ys: Fs(), +x: Rl.Fragment, +js: Tr(), +xs: Fs(), +m0: R.Names(), +m: R.Names(), +n: P.Numbered(ys, 0n), +h: Mk.Marked(ys, js, xs, m0, m, None{}), +lt: {Nat.is_lt(Mk.Idx(x), R.Len(ys)) == True{} : Bool}, +e: {Cl.Get(js, Mk.Idx(x)) == Some{x} : Si.Piece()}) ->
  {Mk.Find(ys, Mk.Idx(x)) == Some{x} : Si.Piece()}:
  mark.if(ys, x, js, xs, m0, m, e, here.at(ys, Mk.Idx(x), js, xs, m0, m, n, h, lt))

# The walk of the marks
# ---------------------

# t is the part of js below some path
type Sub<-js: Tr(), -d: Nat, -t: Tr()> is Data:
  Sub.top{e: {js == t : Tr()}, n: {32n == d : Nat}}
  Sub.lo{hi: Tr(), prev: Sub<js, 1n+d, Bt.BitTree.node{t, hi}>}
  Sub.hi{lo: Tr(), prev: Sub<js, 1n+d, Bt.BitTree.node{lo, t}>}

def Point(+js: Tr(), +m: Si.Piece()) -> Data:
  Sigma<&2, &2, Word(32n), w => {Bt.BitTree.get(Rl.Fragment, 32n, w, js) == m : Si.Piece()}>

def top.go(+js: Tr(), -d: Nat, n: {32n == d : Nat}) -> (@+w: Word(d) -> Point(js, Bt.BitTree.get(Rl.Fragment, d, w, js))):
  %n : (@+w: Word(_) -> Point(js, Bt.BitTree.get(Rl.Fragment, _, w, js)))
  w => (w, {==})

def top.at(+js: Tr(), -d: Nat, -t: Tr(), +w: Word(d), e: {js == t : Tr()}, n: {32n == d : Nat}) -> Point(js, Bt.BitTree.get(Rl.Fragment, d, w, t)):
  %e : Point(js, Bt.BitTree.get(Rl.Fragment, d, w, _))
  top.go(js, d, n)(w)

def sub.at(+js: Tr(), -d: Nat, -t: Tr(), h: Sub<js, d, t>, +w: Word(d)) -> Point(js, Bt.BitTree.get(Rl.Fragment, d, w, t)):
  match h:
    case Sub.top{e, n}:
      top.at(js, d, t, w, e, n)
    case Sub.lo{+hi, prev}:
      sub.at(js, 1n+d, Bt.BitTree.node{t, hi}, prev, WCon{False{}, w})
    case Sub.hi{+lo, prev}:
      sub.at(js, 1n+d, Bt.BitTree.node{lo, t}, prev, WCon{True{}, w})

def leaf.get(+js: Tr(), +x: Rl.Fragment, +pj: Ss.Path<js>, +small: P.Small(Mk.Idx(x)), p: Point(js, Some{x})) -> {Cl.Get(js, Mk.Idx(x)) == Some{x} : Si.Piece()}:
  match p:
    case Tuple{+w, +e}:
      %Equal.sym(U32, U32.from_nat(Mk.Idx(x)), U32{w}, Ss.path.at(js, U32{w}, x, pj, e)) : {Bt.BitTree.get32(Rl.Fragment, js, _) == Some{x} : Si.Piece()}
      e

def leaf.fine(b: Bool, +x: Rl.Fragment, +js: Tr(), +pj: Ss.Path<js>, +ys: Fs(), +xs: Fs(), +m0: R.Names(), +m: R.Names(), +n: P.Numbered(ys, 0n), +h: Mk.Marked(ys, js, xs, m0, m, None{}), +old: Nat, +le: {Nat.is_le(old, R.Len(ys)) == True{} : Bool}, +small: P.Small(R.Len(ys)),
  +r: Fs(), fr: Fine(r, ys, old), p: Point(js, Some{x}), +e: {Nat.is_lt(Mk.Idx(x), old) == b : Bool}) -> Fine(Ct.If(~Fs(), b, u => Con{x, r}, u => r), ys, old):
  match b:
    case True{}:
      +lt = K.lt.le.lt(Mk.Idx(x), old, R.Len(ys), e, le)
      ((mark.is(ys, x, js, xs, m0, m, n, h, lt, leaf.get(js, x, pj, N.fits.le(Nu.n32(), Mk.Idx(x), R.Len(ys), K.lt.weak(Mk.Idx(x), R.Len(ys), lt), small), p)), e), fr)
    case False{}:
      fr

# FACT: the marks below old are pieces of the row
def old.fine(d: Nat, t: Tr(), +js: Tr(), +sub: Sub<js, d, t>, +wt: {Btp.Wf(Rl.Fragment, t, d) == True{} : Bool}, +pj: Ss.Path<js>, +ys: Fs(), +xs: Fs(), +m0: R.Names(), +m: R.Names(), +n: P.Numbered(ys, 0n), +h: Mk.Marked(ys, js, xs, m0, m, None{}), +old: Nat,
  +le: {Nat.is_le(old, R.Len(ys)) == True{} : Bool}, +small: P.Small(R.Len(ys)), +r: Fs(), fr: Fine(r, ys, old)) -> Fine(Rl.Changes.old(t, old, r), ys, old):
  match d t:
    case 0n Bt.BitTree.none{}:
      fr
    case 1n+_ Bt.BitTree.none{}:
      fr
    case 0n Bt.BitTree.leaf{Rl.Fragment{+i, +w, +k, +ws}}:
      +x : Rl.Fragment = Rl.Fragment{i, w, k, ws}
      leaf.fine(Nat.is_lt(i, old), x, js, pj, ys, xs, m0, m, n, h, old, le, small, r, fr, sub.at(js, 0n, Bt.BitTree.leaf{x}, sub, WNil{}), {==})
    case 1n+_ Bt.BitTree.leaf{+x}:
      K.ff(Fine(Rl.Changes.old(Bt.BitTree.leaf{x}, old, r), ys, old), wt)
    case 0n Bt.BitTree.node{+lo, +hi}:
      K.ff(Fine(Rl.Changes.old(Bt.BitTree.node{lo, hi}, old, r), ys, old), wt)
    case 1n++e Bt.BitTree.node{+lo, +hi}:
      +wl = K.and.l(Btp.Wf(Rl.Fragment, lo, e), Btp.Wf(Rl.Fragment, hi, e), wt)
      +wh = K.and.r(Btp.Wf(Rl.Fragment, lo, e), Btp.Wf(Rl.Fragment, hi, e), wt)
      old.fine(e, lo, js, Sub.lo{hi, sub}, wl, pj, ys, xs, m0, m, n, h, old, le, small, Rl.Changes.old(hi, old, r), old.fine(e, hi, js, Sub.hi{lo, sub}, wh, pj, ys, xs, m0, m, n, h, old, le, small, r, fr))

def or.true(b: Bool) -> {Bool.or(b, True{}) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def leaf.keep(b: Bool, +x: Rl.Fragment, +r: Fs(), +i: Nat, h: {Hit(r, i) == True{} : Bool}) -> {Hit(Ct.If(~Fs(), b, u => Con{x, r}, u => r), i) == True{} : Bool}:
  match b:
    case True{}:
      %Equal.sym(Bool, Hit(r, i), True{}, h) : {Bool.or(Nat.is_eq(i, Mk.Idx(x)), _) == True{} : Bool}
      or.true(Nat.is_eq(i, Mk.Idx(x)))
    case False{}:
      h

def old.keep(t: Tr(), +old: Nat, +r: Fs(), +i: Nat, h: {Hit(r, i) == True{} : Bool}) -> {Hit(Rl.Changes.old(t, old, r), i) == True{} : Bool}:
  match t:
    case Bt.BitTree.none{}:
      h
    case Bt.BitTree.leaf{Rl.Fragment{+j, +w, +k, +ws}}:
      leaf.keep(Nat.is_lt(j, old), Rl.Fragment{j, w, k, ws}, r, i, h)
    case Bt.BitTree.node{+lo, +hi}:
      old.keep(lo, old, Rl.Changes.old(hi, old, r), i, old.keep(hi, old, r, i, h))

def leaf.hit(b: Bool, +x: Rl.Fragment, +old: Nat, +r: Fs(), +e: {Nat.is_lt(Mk.Idx(x), old) == b : Bool}, +lt: {Nat.is_lt(Mk.Idx(x), old) == True{} : Bool}) -> {Hit(Ct.If(~Fs(), b, u => Con{x, r}, u => r), Mk.Idx(x)) == True{} : Bool}:
  match b:
    case True{}:
      %Equal.sym(Bool, Nat.is_eq(Mk.Idx(x), Mk.Idx(x)), True{}, eq.self(Mk.Idx(x))) : {Bool.or(_, Hit(r, Mk.Idx(x))) == True{} : Bool}
      {==}
    case False{}:
      K.ft({Hit(r, Mk.Idx(x)) == True{} : Bool}, K.sym_trans(Bool, Nat.is_lt(Mk.Idx(x), old), True{}, False{}, lt, e))

def leaf.some(y: Rl.Fragment, +x: Rl.Fragment, +old: Nat, +r: Fs(), +lt: {Nat.is_lt(Mk.Idx(x), old) == True{} : Bool}, e: {Some{y} == Some{x} : Si.Piece()}) -> {Hit(Rl.Changes.old(Bt.BitTree.leaf{y}, old, r), Mk.Idx(x)) == True{} : Bool}:
  match y:
    case Rl.Fragment{+j, +w, +k, +ws}:
      +z : Rl.Fragment = Rl.Fragment{j, w, k, ws}
      +ez = K.some.inj(Rl.Fragment, z, x, e)
      %ez : {Hit(Rl.Changes.old(Bt.BitTree.leaf{z}, old, r), Mk.Idx(_)) == True{} : Bool}
      leaf.hit(Nat.is_lt(j, old), z, old, r, {==}, (%Equal.sym(Rl.Fragment, z, x, ez) : {Nat.is_lt(Mk.Idx(_), old) == True{} : Bool}; lt))

# FACT: each mark below old is there
def old.hit(d: Nat, w: Word(d), t: Tr(), +x: Rl.Fragment, +old: Nat, +r: Fs(), +lt: {Nat.is_lt(Mk.Idx(x), old) == True{} : Bool}, e: {Bt.BitTree.get(Rl.Fragment, d, w, t) == Some{x} : Si.Piece()}) -> {Hit(Rl.Changes.old(t, old, r), Mk.Idx(x)) == True{} : Bool}:
  match d w t:
    case 0n WNil{} Bt.BitTree.none{}:
      K.none.some(Rl.Fragment, {Hit(r, Mk.Idx(x)) == True{} : Bool}, x, e)
    case 0n WNil{} Bt.BitTree.leaf{+y}:
      leaf.some(y, x, old, r, lt, e)
    case 0n WNil{} Bt.BitTree.node{+lo, +hi}:
      K.none.some(Rl.Fragment, {Hit(Rl.Changes.old(Bt.BitTree.node{lo, hi}, old, r), Mk.Idx(x)) == True{} : Bool}, x, e)
    case 1n+p WCon{False{}, u} Bt.BitTree.node{+lo, +hi}:
      old.hit(p, u, lo, x, old, Rl.Changes.old(hi, old, r), lt, e)
    case 1n+p WCon{True{}, u} Bt.BitTree.node{+lo, +hi}:
      old.keep(lo, old, Rl.Changes.old(hi, old, r), Mk.Idx(x), old.hit(p, u, hi, x, old, r, lt, e))
    case 1n+_ WCon{False{}, _} Bt.BitTree.none{}:
      K.none.some(Rl.Fragment, {Hit(r, Mk.Idx(x)) == True{} : Bool}, x, e)
    case 1n+_ WCon{True{}, _} Bt.BitTree.none{}:
      K.none.some(Rl.Fragment, {Hit(r, Mk.Idx(x)) == True{} : Bool}, x, e)
    case 1n+_ WCon{False{}, _} Bt.BitTree.leaf{+y}:
      K.none.some(Rl.Fragment, {Hit(Rl.Changes.old(Bt.BitTree.leaf{y}, old, r), Mk.Idx(x)) == True{} : Bool}, x, e)
    case 1n+_ WCon{True{}, _} Bt.BitTree.leaf{+y}:
      K.none.some(Rl.Fragment, {Hit(Rl.Changes.old(Bt.BitTree.leaf{y}, old, r), Mk.Idx(x)) == True{} : Bool}, x, e)

def get.hit(k: U32, +js: Tr(), +x: Rl.Fragment, +old: Nat, +lt: {Nat.is_lt(Mk.Idx(x), old) == True{} : Bool}, e: {Bt.BitTree.get32(Rl.Fragment, js, k) == Some{x} : Si.Piece()}) -> {Hit(Rl.Changes.old(js, old, Nil{}), Mk.Idx(x)) == True{} : Bool}:
  match k:
    case U32{+w}:
      old.hit(32n, w, js, x, old, Nil{}, lt, e)

def app.if(b: Bool, +x: Rl.Fragment, +r: Fs(), +q: Fs()) -> {Ct.If(~Fs(), b, u => Con{x, K.app(Rl.Fragment, r, q)}, u => K.app(Rl.Fragment, r, q)) == K.app(Rl.Fragment, Ct.If(~Fs(), b, u => Con{x, r}, u => r), q) : Fs()}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# FACT: the list goes on with r
def old.app(t: Tr(), +old: Nat, +r: Fs(), +q: Fs()) -> {Rl.Changes.old(t, old, K.app(Rl.Fragment, r, q)) == K.app(Rl.Fragment, Rl.Changes.old(t, old, r), q) : Fs()}:
  match t:
    case Bt.BitTree.none{}:
      {==}
    case Bt.BitTree.leaf{Rl.Fragment{+j, +w, +k, +ws}}:
      app.if(Nat.is_lt(j, old), Rl.Fragment{j, w, k, ws}, r, q)
    case Bt.BitTree.node{+lo, +hi}:
      Equal.trans(Fs(), Rl.Changes.old(lo, old, Rl.Changes.old(hi, old, K.app(Rl.Fragment, r, q))), Rl.Changes.old(lo, old, K.app(Rl.Fragment, Rl.Changes.old(hi, old, r), q)), K.app(Rl.Fragment, Rl.Changes.old(lo, old, Rl.Changes.old(hi, old, r)), q),
        Equal.cong(Fs(), Fs(), l => Rl.Changes.old(lo, old, l), Rl.Changes.old(hi, old, K.app(Rl.Fragment, r, q)), K.app(Rl.Fragment, Rl.Changes.old(hi, old, r), q), old.app(hi, old, r, q)), old.app(lo, old, Rl.Changes.old(hi, old, r), q))
