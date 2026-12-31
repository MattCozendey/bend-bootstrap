# lanes: the old cells that the program still needs point only to such cells
# =========================================================================
#
# After a collection the old space may have cells that nobody needs, and nothing is known of their words. The state of the lanes says only that its cells are there. So the first lane may leave them out: with the cells that
# the words of the call and the watched frames reach (Picked of Compiler/Runtime/proofs/lane_reached.bend), all these words hold what they held, and each of the cells points to such a cell or to the bottom frame. This is what
# Pieces.make asks when it shows the old cells and there is no checkpoint before it.
#
#   facts.of  what the words of the reached cells are
#   closed    the cells that are picked point to picked ones
#   reached   the three together, for two lists of words

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Runtime/proofs/lane_shown.bend as Lh
import ../../../../Compiler/Runtime/proofs/lane_reached.bend as Rc
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_apart.bend as Ap
import ./lanes_halt_trees.bend as T
import ./lanes_halt_moves.bend as Mv
import ./lanes_ground.bend as E

# What a reached cell has
# -----------------------

# the n words at a are the bottom frame, or point only to cells of ks
def Fact(+a: Nat, +n: Nat, +ks: H.Spots(), +m: H.Mem()) -> Data:
  Gc.Alt({a == Rt.Bottom.frame() : Nat}, Hp.Ex(Gc.Tree, xs => Gc.And({Gc.Tree.count(xs) == n : Nat}, Gc.And(Lh.Yes(Lh.Tree.is_bare(xs)), Lh.Sees.at(xs, m, Nil{}, Nil{}, ks, Gc.At.list{a})))))

def Facts(js: H.Spots(), +ks: H.Spots(), +m: H.Mem()) -> Data:
  match js:
    case Nil{}:
      Unit
    case Con{Gc.Spot{+a, +n}, rest}:
      Gc.And(Fact(a, n, ks, m), Facts(rest, ks, m))

def facts.app(js: H.Spots(), +qs: H.Spots(), +ks: H.Spots(), +m: H.Mem(), h: Facts(js, ks, m), g: Facts(qs, ks, m)) -> Facts(Kp.app(js, qs), ks, m):
  match js h:
    case Nil{} _:
      g
    case Con{Gc.Spot{_, _}, +rest} Tuple{e, t}:
      (e, facts.app(rest, qs, ks, m, t, g))

# the bottom frame reaches nothing
def facts.leaves(xs: Gc.Tree, +m: H.Mem(), +ks: H.Spots(), +a: Nat, h: Gc.Holds.leaves(xs, m, a)) -> Facts(Rc.Hits(xs, m, Gc.At.list{a}), ks, m):
  match xs h:
    case Gc.Tree.nil{} _:
      Unit{}
    case Gc.Tree.con{Gc.Tree.leaf{_}, +rest} Tuple{_, Tuple{_, t}}:
      facts.leaves(rest, m, ks, 1n+a, t)
    case Gc.Tree.con{Gc.Tree.cell{_, _, _}, _} e:
      match e:
    case Gc.Tree.con{Gc.Tree.nil{}, _} e:
      match e:
    case Gc.Tree.con{Gc.Tree.con{_, _}, _} e:
      match e:
    case Gc.Tree.leaf{_} e:
      match e:
    case Gc.Tree.cell{_, _, _} e:
      match e:

def facts.at(+t: Nt.Cell, +xs: Gc.Tree, +m: H.Mem(), +ks: H.Spots(), +a: Nat, wh: Lh.Where(t, xs, m, Nil{}, Nil{}, ks, a), ih: Lh.Sees.at(xs, m, Nil{}, Nil{}, ks, Gc.At.list{a}) -> Facts(Rc.Hits(xs, m, Gc.At.list{a}), ks, m)) ->
  Gc.And(Fact(a, Gc.Tree.count(xs), ks, m), Facts(Rc.Hits(xs, m, Gc.At.list{a}), ks, m)):
  match wh:
    case Inl{(e, _)}:
      match e:
    case Inr{Inl{(e, _)}}:
      match e:
    case Inr{Inr{Inl{(_, (bare, +kids))}}}:
      (Inr{(xs, ({==}, (bare, kids)))}, ih(kids))
    case Inr{Inr{Inr{(_, (g, (_, lv)))}}}:
      (Inl{g}, facts.leaves(xs, m, ks, a, lv))

def facts.cell(+t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +m: H.Mem(), +ks: H.Spots(), +w: Nt.Wd, h: Lh.Cell.of(t, d, xs, m, Nil{}, Nil{}, ks, w), ih: @+a: Nat -> Lh.Sees.at(xs, m, Nil{}, Nil{}, ks, Gc.At.list{a}) -> Facts(Rc.Hits(xs, m, Gc.At.list{a}), ks, m)) ->
  Facts(Rc.Hits(Gc.Tree.cell{t, d, xs}, m, Gc.At.word{w}), ks, m):
  (+a, (+o, (+e, (_, (_, wh))))) = h
  %Equal.sym(Nat, Lh.Wd.at(w), a, Equal.cong(Nt.Wd, Nat, u => Lh.Wd.at(u), w, Nt.Wd.ptr{t, d, a, o}, e)) : Gc.And(Fact(_, Gc.Tree.count(xs), ks, m), Facts(Rc.Hits(xs, m, Gc.At.list{_}), ks, m))
  facts.at(t, xs, m, ks, a, wh, ih(a))

# LEMMA: all that a tree reaches, when it needs only the cells ks
def facts.of(x: Gc.Tree, +m: H.Mem(), +ks: H.Spots(), p: Gc.At, h: Lh.Sees.at(x, m, Nil{}, Nil{}, ks, p)) -> Facts(Rc.Hits(x, m, p), ks, m):
  match x p h:
    case Gc.Tree.leaf{_} Gc.At.word{_} _:
      Unit{}
    case Gc.Tree.cell{+t, +d, +xs} Gc.At.word{+w} g:
      facts.cell(t, d, xs, m, ks, w, Lh.cell.inv(t, d, xs, m, Nil{}, Nil{}, ks, w, g), +a => h0 => facts.of(xs, m, ks, Gc.At.list{a}, h0))
    case Gc.Tree.nil{} Gc.At.list{_} _:
      Unit{}
    case Gc.Tree.con{+z, +xs} Gc.At.list{+a} Tuple{g, gs}:
      facts.app(Rc.Hits(z, m, Gc.At.word{Nt.Mem.get(m, a)}), Rc.Hits(xs, m, Gc.At.list{1n+a}), ks, m, facts.of(z, m, ks, Gc.At.word{Nt.Mem.get(m, a)}, g), facts.of(xs, m, ks, Gc.At.list{1n+a}, gs))
    case Gc.Tree.leaf{_} Gc.At.list{_} g:
      match g:
    case Gc.Tree.cell{_, _, _} Gc.At.list{_} g:
      match g:
    case Gc.Tree.nil{} Gc.At.word{_} g:
      match g:
    case Gc.Tree.con{_, _} Gc.At.word{_} g:
      match g:

# The picked cells
# ----------------

def fact.step(c: Bool, +b: Nat, +k: Nat, +rest: H.Spots(), +ks: H.Spots(), +m: H.Mem(), +a: Nat, +n: Nat, +i: {Rc.Is(Gc.Spot{b, k}, a, n) == c : Bool}, +e: {Bool.or(c, Rc.Hit(rest, a, n)) == True{} : Bool}, f: Fact(b, k, ks, m), next: {Rc.Hit(rest, a, n) == True{} : Bool} -> Fact(a, n, ks, m)) -> Fact(a, n, ks, m):
  match c:
    case True{}:
      %K.eq.nat(b, a, K.and.l(Nat.is_eq(b, a), Nat.is_eq(k, n), i)) : Fact(_, n, ks, m)
      %K.eq.nat(k, n, K.and.r(Nat.is_eq(b, a), Nat.is_eq(k, n), i)) : Fact(b, _, ks, m)
      f
    case False{}:
      next(e)

def fact.hit(hs: H.Spots(), +ks: H.Spots(), +m: H.Mem(), +a: Nat, +n: Nat, h: Facts(hs, ks, m), e: {Rc.Hit(hs, a, n) == True{} : Bool}) -> Fact(a, n, ks, m):
  match hs h:
    case Nil{} _:
      K.ff(Fact(a, n, ks, m), e)
    case Con{Gc.Spot{+b, +k}, +rest} Tuple{f, +t}:
      fact.step(Rc.Is(Gc.Spot{b, k}, a, n), b, k, rest, ks, m, a, n, {==}, e, f, e0 => fact.hit(rest, ks, m, a, n, t, e0))

def fact.high(+a: Nat, +n: Nat, +ks: H.Spots(), +m: H.Mem(), +four: Gc.Le(4n, a), f: Fact(a, n, ks, m)) -> Hp.Ex(Gc.Tree, xs => Gc.And({Gc.Tree.count(xs) == n : Nat}, Gc.And(Lh.Yes(Lh.Tree.is_bare(xs)), Lh.Sees.at(xs, m, Nil{}, Nil{}, ks, Gc.At.list{a})))):
  match f:
    case Inl{e}:
      K.ff(Hp.Ex(Gc.Tree, xs => Gc.And({Gc.Tree.count(xs) == n : Nat}, Gc.And(Lh.Yes(Lh.Tree.is_bare(xs)), Lh.Sees.at(xs, m, Nil{}, Nil{}, ks, Gc.At.list{a})))), (%e : Gc.Le(4n, _); four))
    case Inr{x}:
      x

def closed.if(b: Bool, +a: Nat, +n: Nat, +ps: H.Spots(), +hs: H.Spots(), +ks: H.Spots(), +m: H.Mem(), +four: Gc.Le(4n, a), +fs: Facts(hs, ks, m), e: {Rc.Hit(hs, a, 1n+n) == b : Bool}, ih: Lh.Closed(H.Spots.cells(ps), ks, m)) -> Lh.Closed(H.Spots.cells(Rc.Picked.if(b, a, n, ps)), ks, m):
  match b:
    case True{}:
      (fact.high(a, 1n+n, ks, m, four, fact.hit(hs, ks, m, a, 1n+n, fs, e)), ih)
    case False{}:
      ih

def closed.of(ps: H.Spots(), +hs: H.Spots(), +ks: H.Spots(), +m: H.Mem(), +lo: Nat, +hi: Nat, +four: Gc.Le(4n, lo), +fs: Facts(hs, ks, m), w: Ap.Within(ps, lo, hi)) -> Lh.Closed(H.Spots.cells(Rc.Picked(ps, hs)), ks, m):
  match ps w:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{_, 0n}, +rest} Tuple{_, t}:
      closed.of(rest, hs, ks, m, lo, hi, four, fs, t)
    case Con{Gc.Spot{+a, 1n+(+n)}, +rest} Tuple{Tuple{l, _}, t}:
      closed.if(Rc.Hit(hs, a, 1n+n), a, n, Rc.Picked(rest, hs), hs, ks, m, K.le.trans(4n, lo, a, four, l), fs, {==}, closed.of(rest, hs, ks, m, lo, hi, four, fs, t))

# The words that need them
# ------------------------

# all cells of the old space are shown
def Shut(+olds: H.Spots()) -> H.Spots():
  H.Show.of(S.Lay{Nil{}, olds}, Nil{})

# LEMMA: the picked cells point only to picked ones
def closed(+olds: H.Spots(), +hs: H.Spots(), +m: H.Mem(), +lo: Nat, +hi: Nat, +four: Gc.Le(4n, lo), +fs: Facts(hs, Shut(Rc.Picked(olds, hs)), m), w: Ap.Within(olds, lo, hi)) -> Lh.Closed(Shut(Rc.Picked(olds, hs)), Shut(Rc.Picked(olds, hs)), m):
  +ps = {Rc.Picked(olds, hs) : H.Spots()}
  %Equal.sym(H.Spots(), Ap.app(H.Spots.cells(ps), Nil{}), H.Spots.cells(ps), K.app.nil(Gc.Spot, H.Spots.cells(ps))) : Lh.Closed(_, Shut(ps), m)
  closed.of(olds, hs, Shut(ps), m, lo, hi, four, fs, w)

# one word: it still holds its tree, and the cells that it reaches are known
def word(+x: Gc.Tree, +m: H.Mem(), +olds: H.Spots(), +hs: H.Spots(), +w: Nt.Wd, +bare: S.Yes(S.Tree.is_bare(x)), me: Rc.Met(Rc.Hits(x, m, Gc.At.word{w}), hs), h: Gc.Holds.at(x, m, Nil{}, olds, Gc.At.word{w})) ->
  Gc.And(Gc.Holds.at(x, m, Nil{}, Rc.Picked(olds, hs), Gc.At.word{w}), Facts(Rc.Hits(x, m, Gc.At.word{w}), Shut(Rc.Picked(olds, hs)), m)):
  +ps = {Rc.Picked(olds, hs) : H.Spots()}
  +sees = {Rc.picked.sees(x, m, Nil{}, olds, Nil{}, hs, Gc.At.word{w}, me, T.sees(x, m, Nil{}, olds, Nil{}, Gc.At.word{w}, E.up(x, m, Nil{}, olds, Gc.At.word{w}, h))) : Lh.Sees.at(x, m, Nil{}, ps, Nil{}, Gc.At.word{w})}
  ((%K.app.nil(Gc.Spot, ps) : Gc.Holds.at(x, m, Nil{}, _, Gc.At.word{w}); Lh.sees.gc(x, m, Nil{}, ps, Nil{}, Unit{}, Gc.At.word{w}, sees)),
    facts.of(x, m, Shut(ps), Gc.At.word{w}, T.sees(x, m, Nil{}, Nil{}, Shut(ps), Gc.At.word{w}, H.show.at(x, m, Nil{}, ps, Nil{}, ps, Nil{}, Kp.more.refl(Nil{}), Kp.more.refl(ps), bare, Gc.At.word{w}, Mv.holds(x, m, Nil{}, ps, Nil{}, Gc.At.word{w}, sees)))))

def words.con(+x: Gc.Tree, +rest: Gc.Tree, +m: H.Mem(), +olds: H.Spots(), +hs: H.Spots(), +w: Nt.Wd, +more: H.Mem(), a: Gc.And(Gc.Holds.at(x, m, Nil{}, Rc.Picked(olds, hs), Gc.At.word{w}), Facts(Rc.Hits(x, m, Gc.At.word{w}), Shut(Rc.Picked(olds, hs)), m)),
  b: Gc.And(Ah.Holds.all(rest, m, Nil{}, Rc.Picked(olds, hs), more), Facts(Rc.Hits.all(rest, m, more), Shut(Rc.Picked(olds, hs)), m))) ->
    Gc.And(Ah.Holds.all(Gc.Tree.con{x, rest}, m, Nil{}, Rc.Picked(olds, hs), Con{w, more}), Facts(Rc.Hits.all(Gc.Tree.con{x, rest}, m, Con{w, more}), Shut(Rc.Picked(olds, hs)), m)):
  match a b:
    case Tuple{a1, a2} Tuple{b1, b2}:
      ((Inl{a1}, b1), facts.app(Rc.Hits(x, m, Gc.At.word{w}), Rc.Hits.all(rest, m, more), Shut(Rc.Picked(olds, hs)), m, a2, b2))

def words(zs: Gc.Tree, +m: H.Mem(), +olds: H.Spots(), +hs: H.Spots(), ws: H.Mem(), +bare: S.Yes(S.Tree.is_bare(zs)), +me: Rc.Met(Rc.Hits.all(zs, m, ws), hs), h: Gc.Holds.all(zs, m, Nil{}, olds, ws)) ->
  Gc.And(Ah.Holds.all(zs, m, Nil{}, Rc.Picked(olds, hs), ws), Facts(Rc.Hits.all(zs, m, ws), Shut(Rc.Picked(olds, hs)), m)):
  match zs ws h:
    case Gc.Tree.nil{} Nil{} _:
      (Unit{}, Unit{})
    case Gc.Tree.con{+x, +rest} Con{+w, +more} Tuple{a, b}:
      words.con(x, rest, m, olds, hs, w, more, word(x, m, olds, hs, w, K.and.l(S.Tree.is_bare(x), S.Tree.is_bare(rest), bare), Rc.met.left(Rc.Hits(x, m, Gc.At.word{w}), Rc.Hits.all(rest, m, more), hs, me), a),
        words(rest, m, olds, hs, more, K.and.r(S.Tree.is_bare(x), S.Tree.is_bare(rest), bare), Rc.met.right(Rc.Hits(x, m, Gc.At.word{w}), Rc.Hits.all(rest, m, more), hs, me), b))
    case Gc.Tree.nil{} Con{_, _} e:
      match e:
    case Gc.Tree.con{_, _} Nil{} e:
      match e:
    case Gc.Tree.leaf{_} Nil{} e:
      match e:
    case Gc.Tree.leaf{_} Con{_, _} e:
      match e:
    case Gc.Tree.cell{_, _, _} Nil{} e:
      match e:
    case Gc.Tree.cell{_, _, _} Con{_, _} e:
      match e:

# all cells that the words ws and vs reach
def Reach(+xs: Gc.Tree, +ws: H.Mem(), +zs: Gc.Tree, +vs: H.Mem(), +m: H.Mem()) -> H.Spots():
  Kp.app(Rc.Hits.all(xs, m, ws), Rc.Hits.all(zs, m, vs))

def Reached(+m: H.Mem(), +olds: H.Spots(), +xs: Gc.Tree, +ws: H.Mem(), +zs: Gc.Tree, +vs: H.Mem()) -> Data:
  Gc.And(Ah.Holds.all(xs, m, Nil{}, olds, ws), Gc.And(Ah.Holds.all(zs, m, Nil{}, olds, vs), Lh.Closed(Shut(olds), Shut(olds), m)))

def reached.of(+m: H.Mem(), +olds: H.Spots(), +xs: Gc.Tree, +ws: H.Mem(), +zs: Gc.Tree, +vs: H.Mem(), +old: Nat, +top: Nat, +four: Gc.Le(4n, old), +inn: Ap.Within(olds, old, top),
  a: Gc.And(Ah.Holds.all(xs, m, Nil{}, Rc.Picked(olds, Reach(xs, ws, zs, vs, m)), ws), Facts(Rc.Hits.all(xs, m, ws), Shut(Rc.Picked(olds, Reach(xs, ws, zs, vs, m))), m)),
  b: Gc.And(Ah.Holds.all(zs, m, Nil{}, Rc.Picked(olds, Reach(xs, ws, zs, vs, m)), vs), Facts(Rc.Hits.all(zs, m, vs), Shut(Rc.Picked(olds, Reach(xs, ws, zs, vs, m))), m))) -> Reached(m, Rc.Picked(olds, Reach(xs, ws, zs, vs, m)), xs, ws, zs, vs):
  match a b:
    case Tuple{a1, a2} Tuple{b1, b2}:
      (a1, (b1, closed(olds, Reach(xs, ws, zs, vs, m), m, old, top, four, facts.app(Rc.Hits.all(xs, m, ws), Rc.Hits.all(zs, m, vs), Shut(Rc.Picked(olds, Reach(xs, ws, zs, vs, m))), m, a2, b2), inn)))

# LEMMA: without an array, the words ws of the call and vs of the watched frames hold with the picked cells what they held with all old ones, and these cells are closed
def reached(+m: H.Mem(), +olds: H.Spots(), +xs: Gc.Tree, +ws: H.Mem(), +zs: Gc.Tree, +vs: H.Mem(), +old: Nat, +top: Nat, +four: Gc.Le(4n, old), +inn: Ap.Within(olds, old, top), +none: H.Flat.none(m), +bx: S.Yes(S.Tree.is_bare(xs)), +bz: S.Yes(S.Tree.is_bare(zs)),
  h: Ah.Holds.all(xs, m, Nil{}, olds, ws), g: Ah.Holds.all(zs, m, Nil{}, olds, vs)) -> Reached(m, Rc.Picked(olds, Reach(xs, ws, zs, vs, m)), xs, ws, zs, vs):
  +hs = {Reach(xs, ws, zs, vs, m) : H.Spots()}
  +js = {Rc.Hits.all(xs, m, ws) : H.Spots()}
  +qs = {Rc.Hits.all(zs, m, vs) : H.Spots()}
  +me = {Rc.met.refl(hs) : Rc.Met(hs, hs)}
  reached.of(m, olds, xs, ws, zs, vs, old, top, four, inn, words(xs, m, olds, hs, ws, bx, Rc.met.left(js, qs, hs, me), E.plain.all(xs, m, Nil{}, olds, ws, none, Ah.all.each(xs, m, Nil{}, olds, ws, h))),
    words(zs, m, olds, hs, vs, bz, Rc.met.right(js, qs, hs, me), E.plain.all(zs, m, Nil{}, olds, vs, none, Ah.all.each(zs, m, Nil{}, olds, vs, g))))
