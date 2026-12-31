# Link: a step, and the program that it makes
# ===========================================
#
# When the pages of a program are those of its homes, so are the pages after a step
# (step.paged). The pages of the empty program are (empty.paged).

import Base
import ../../../../Shared/proofs/word.bend as Wo
import ../../Object/impl.bend as Ob
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../impl.bend as Lk
import ../../../shared/proofs/registry.bend as G
import ./num_edit.bend as E
import ./num_tree.bend as R
import ./num_hash.bend as Hs
import ./num_state.bend as St
import ./num_pages.bend as Pa
import ./num_count.bend as C
import ./num_form.bend as Fo
import ./num_made.bend as Mk
import ../../../../Shared/proofs/order.bend as Ord
import ../../../shared/backend.bend as Be
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../shared/proofs/turns.bend as Tu

# A tree without pages
# --------------------

# it is good for any layout
def good.none(d: Nat, +a: Nat, +y: Lk.Layout, +z: Lk.Layout, +deep: Nat, +t: Lk.Pages, h: R.Good(d, 0n, a, y, deep, t)) -> R.Good(d, 0n, a, z, deep, t):
  match d:
    case 0n:
      h
    case 1n++e:
      (p, g) = h
      (l, r) = g
      (p, (good.none(e, a, y, z, deep, Lk.Pages.lo(t), l), good.none(e, Nat.add(a, R.Two(e)), y, z, deep, Lk.Pages.hi(t), r)))

def empty.good(d: Nat, +a: Nat, +y: Lk.Layout, +deep: Nat) -> R.Good(d, 0n, a, y, deep, Lk.Pages.none{}):
  match d:
    case 0n:
      {==}
    case 1n++e:
      ({==}, (empty.good(e, a, y, deep), empty.good(e, Nat.add(a, R.Two(e)), y, deep)))

def empty.sound(d: Nat, +deep: Nat, +g: G.Reg(Ob.Obj), +b: U32, +a: Nat) -> St.Sound(d, deep, g, b, a, Lk.Pages.none{}):
  match d:
    case 0n:
      (Unit{}, Unit{})
    case 1n++e:
      (empty.sound(e, deep, g, b, a), empty.sound(e, deep, g, b, Nat.add(a, R.Two(e))))

# FACT: the empty program has the pages of no home
def empty.paged(+deep: Nat) -> St.Paged(deep, Nil{}, Lk.Linked.empty()):
  ({==}, (empty.good(deep, 0n, Lk.Linked.layout(Lk.Linked.empty()), deep), (empty.sound(deep, deep, Nil{}, Lk.Linked.width(Lk.Linked.empty()), 0n), Unit{})))

# Layouts
# -------

def layout.eq(y: Lk.Layout, z: Lk.Layout, h: {Lk.Layout.is_eq(y, z) == True{} : Bool}) -> {y == z : Lk.Layout}:
  match y z:
    case Lk.Layout{+r, +v} Lk.Layout{+s, +w}:
      +g = {h : {Bool.and(U32.is_eq(r, s), Nat.is_eq(v, w)) == True{} : Bool}}
      %Ord.u32.eq(r, s, Wo.is_eq.cmp(U32.cmp(r, s), K.and.l(U32.is_eq(r, s), Nat.is_eq(v, w), g))) : {Lk.Layout{r, v} == Lk.Layout{_, w} : Lk.Layout}
      %K.eq.nat(v, w, K.and.r(U32.is_eq(r, s), Nat.is_eq(v, w), g)) : {Lk.Layout{r, v} == Lk.Layout{r, _} : Lk.Layout}
      {==}

# the number of pages for n functions
def Wide(n: Nat) -> U32:
  Lk.Form.count(Lk.Form.of(U32.from_nat(n)))

# the tree of the program o for another layout, when the step can start from it
def turn(b: Bool, +deep: Nat, +n: Nat, +y: Lk.Layout, +z: Lk.Layout, +t: Lk.Pages, eb: {Nat.is_eq(n, 0n) == b : Bool}, h: {Bool.or(b, Lk.Layout.is_eq(y, z)) == True{} : Bool}, +g: R.Good(deep, U32.to_nat(Wide(n)), 0n, y, deep, t)) -> R.Good(deep, U32.to_nat(Wide(n)), 0n, z, deep, t):
  match b:
    case True{}:
      +e = K.eq.nat(n, 0n, eb)
      %Equal.sym(Nat, n, 0n, e) : R.Good(deep, U32.to_nat(Wide(_)), 0n, z, deep, t)
      good.none(deep, 0n, y, z, deep, t, (%e : R.Good(deep, U32.to_nat(Wide(_)), 0n, y, deep, t); g))
    case False{}:
      %layout.eq(y, z, h) : R.Good(deep, U32.to_nat(Wide(n)), 0n, _, deep, t)
      g

# Pages for all functions
# -----------------------

def room.of(n: Nat, +m: Nat, +e: {m == n : Nat}, h: {N.fits(Nu.n27(), m) == True{} : Bool}) -> {Bool.or(Nat.is_eq(n, 0n), U32.is_lt(0, Wide(m))) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n++k:
      %Equal.sym(Nat, m, 1n+k, e) : {U32.is_lt(0, Wide(_)) == True{} : Bool}
      Fo.form.some(k, (%e : {N.fits(Nu.n27(), _) == True{} : Bool}; h))

# The step
# --------

def paged.count(-deep: Nat, -g: G.Reg(Ob.Obj), -l: Lk.Linked, p: St.Paged(deep, g, l)) -> {Lk.Linked.count(l) == St.Count(g) : Nat}:
  (a, _) = p
  a

def paged.right(-deep: Nat, -g: G.Reg(Ob.Obj), -l: Lk.Linked, p: St.Paged(deep, g, l)) -> Pa.Right(deep, g, Lk.Linked.width(l), Lk.Linked.layout(l), Lk.Linked.pages(l)):
  (_, a) = p
  a

def layout.of(+rt: Ob.Obj, +n: Nat) -> Lk.Layout:
  Lk.Layout{U32.from_nat(Lk.Runtime.end(rt)), Lk.Form.places(Lk.Form.of(U32.from_nat(n)))}

# the pages of before, for the layout of after
def turned(+deep: Nat, +g: G.Reg(Ob.Obj), +n: Nat, +y: Lk.Layout, +z: Lk.Layout, +t: Lk.Pages, h: {Bool.or(Nat.is_eq(n, 0n), Lk.Layout.is_eq(y, z)) == True{} : Bool}, +r: Pa.Right(deep, g, Wide(n), y, t)) -> Pa.Right(deep, g, Wide(n), z, t):
  (turn(Nat.is_eq(n, 0n), deep, n, y, z, t, {==}, h, Pa.right.good(deep, g, Wide(n), y, t, r)), (Pa.right.sound(deep, g, Wide(n), y, t, r), Pa.right.whole(deep, g, Wide(n), y, t, r)))

# FACT: after a step the pages are those of the homes after the edits
def step.paged(o: Lk.Linked, +deep: Nat, +rt: Ob.Obj, +es: List<&2, Be.Edit<Ob.Obj>>, +g: G.Reg(Ob.Obj), +dp: Hs.Deep(deep), +gi: G.Is(Ob.Obj, g), +fr: Tu.Fair(Ob.Obj, es, g), st: {Mk.Starts(o, rt, es) == True{} : Bool}, +p: St.Paged(deep, g, o),
  +few: {N.fits(Nu.n27(), Lk.Linked.count(Lk.Linked.edited(o, rt, es))) == True{} : Bool}) -> St.Paged(deep, G.Reg.edits(Ob.Obj, es, g), Lk.Step.linked(Lk.Step.on(o, Lk.Linked.edited(o, rt, es), es, deep))):
  match o:
    case Lk.Linked{+old, +ms, +ls, +n, +t}:
      +l = {Lk.Linked{old, ms, ls, n, t} : Lk.Linked}
      +m = Lk.Edits.count(es, n)
      +em = C.edits.count(es, g, n, gi, fr, paged.count(deep, g, l, p))
      (em, Pa.new.right(deep, g, Wide(n), Wide(m), layout.of(rt, m), t, es, dp,
        turned(deep, g, n, layout.of(old, n), layout.of(rt, m), t, st, paged.right(deep, g, l, p)), gi, fr, room.of(St.Count(G.Reg.edits(Ob.Obj, es, g)), m, em, few)))
