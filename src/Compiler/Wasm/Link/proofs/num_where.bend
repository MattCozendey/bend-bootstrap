# Link: the numbers of all functions
# ==================================
#
# TAt is the number of a function in the pages of a program. After a step the pages give
# new numbers as num_rel says (tree.rel).

import Base
import ../../../Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../../../Shared/proofs/kit.bend as K
import ../impl.bend as Lk
import ../numbers.bend as Nb
import ./num_edit.bend as E
import ./num_tree.bend as R
import ./num_cells.bend as C
import ./num_mem.bend as Me
import ./num_rel.bend as Re
import ./num_state.bend as St
import ../../../../Shared/proofs/arith.bend as A

# Pages
# -----

def Its(t: Lk.Pages) -> Re.Slots():
  Lk.Slots.or(Lk.Pages.slots(t))

# the number of z in the tree t, whose first page is a
def TAt(d: Nat, +t: Lk.Pages, +a: U32, +y: Lk.Layout, +z: Lk.Func) -> Re.Where():
  match d:
    case 0n:
      Re.At(Its(t), Lk.Layout.at(y, a), z)
    case 1n++e:
      E.First(U32, TAt(e, Lk.Pages.lo(t), a, y, z), TAt(e, Lk.Pages.hi(t), U32.add(a, U32.shln(1, e)), y, z))

# how many slots of the tree have it
def TTimes(d: Nat, +t: Lk.Pages, +z: Lk.Func) -> Nat:
  match d:
    case 0n:
      C.Slots.times(Its(t), z)
    case 1n++e:
      Nat.add(TTimes(e, Lk.Pages.lo(t), z), TTimes(e, Lk.Pages.hi(t), z))

def tat.none(d: Nat, +t: Lk.Pages, +a: U32, +y: Lk.Layout, +z: Lk.Func, +h: {TTimes(d, t, z) == 0n : Nat}) -> {TAt(d, t, a, y, z) == None{} : Re.Where()}:
  match d:
    case 0n:
      Re.at.none(Its(t), Lk.Layout.at(y, a), z, h)
    case 1n++e:
      %Equal.sym(Re.Where(), TAt(e, Lk.Pages.lo(t), a, y, z), None{}, tat.none(e, Lk.Pages.lo(t), a, y, z, A.add.none.l(TTimes(e, Lk.Pages.lo(t), z), TTimes(e, Lk.Pages.hi(t), z), h))) : {E.First(U32, _, TAt(e, Lk.Pages.hi(t), U32.add(a, U32.shln(1, e)), y, z)) == None{} : Re.Where()}
      tat.none(e, Lk.Pages.hi(t), U32.add(a, U32.shln(1, e)), y, z, A.add.none.r(TTimes(e, Lk.Pages.lo(t), z), TTimes(e, Lk.Pages.hi(t), z), h))

# two parts with at most one of them
def once.of(m: Nat, n: Nat, +x: Re.Where(), +y: Re.Where(), hx: {m == 0n : Nat} -> {x == None{} : Re.Where()}, hy: {n == 0n : Nat} -> {y == None{} : Re.Where()}, h: K.Yes(Nat.is_le(Nat.add(m, n), 1n))) -> Re.Once(x, y):
  match m n:
    case 0n _:
      %Equal.sym(Re.Where(), x, None{}, hx({==})) : Re.Once(_, y)
      Unit{}
    case 1n+_ 0n:
      %Equal.sym(Re.Where(), y, None{}, hy({==})) : Re.Once(x, _)
      {\{Some: _ => Unit{}; \{None: Unit{}; \{}}} : @x2: Re.Where() -> Re.Once(x2, None{})}(x)
    case 1n+p 1n+q:
      K.ff(Re.Once(x, y), {(%K.add.succ(p, q) : K.Yes(Nat.is_le(1n+_, 1n)); h) : K.Yes(Nat.is_le(1n+(1n+Nat.add(p, q)), 1n))})

# Numbers of a tree that changes
# ------------------------------

def Rest() -> Data:
  List<&2, Lk.Put>

def slots.app.if(+b: Bool, +t: Lk.Slot, +i: U32, +x: Rest(), +y: Rest(), +r: Rest(), +z: Lk.Func, h: {Me.Last(x, z) == E.First(U32, Me.Last(r, z), Me.Last(y, z)) : Re.Where()}) ->
  {Me.Last(Lk.Slot.put(b, t, i, x), z) == E.First(U32, Me.Last(r, z), Me.Last(Lk.Slot.put(b, t, i, y), z)) : Re.Where()}:
  +a = Me.At(Bool.and(Bool.not(b), St.Slot.is(t, z)), i)
  %Equal.sym(Re.Where(), Me.Last(Lk.Slot.put(b, t, i, x), z), E.First(U32, Me.Last(x, z), a), Re.last.put(b, t, i, x, z)) : {_ == E.First(U32, Me.Last(r, z), Me.Last(Lk.Slot.put(b, t, i, y), z)) : Re.Where()}
  %Equal.sym(Re.Where(), Me.Last(Lk.Slot.put(b, t, i, y), z), E.First(U32, Me.Last(y, z), a), Re.last.put(b, t, i, y, z)) : {E.First(U32, Me.Last(x, z), a) == E.First(U32, Me.Last(r, z), _) : Re.Where()}
  %Equal.sym(Re.Where(), Me.Last(x, z), E.First(U32, Me.Last(r, z), Me.Last(y, z)), h) : {E.First(U32, _, a) == E.First(U32, Me.Last(r, z), E.First(U32, Me.Last(y, z), a)) : Re.Where()}
  E.or.assoc(U32, Me.Last(r, z), Me.Last(y, z), a)

# some puts more come after them
def slots.app(ss: Re.Slots(), ts: Re.Slots(), +i: U32, +r: Rest(), +z: Lk.Func) -> {Me.Last(Lk.Slots.puts(ss, ts, i, r), z) == E.First(U32, Me.Last(r, z), Me.Last(Re.Puts(ss, ts, i), z)) : Re.Where()}:
  match ss ts:
    case _ Nil{}:
      Equal.sym(Re.Where(), E.First(U32, Me.Last(r, z), None{}), Me.Last(r, z), E.or.none(U32, Me.Last(r, z)))
    case Nil{} Con{+t, +more}:
      slots.app.if(False{}, t, i, Lk.Slots.puts(ss, more, U32.inc(i), r), Re.Puts(ss, more, U32.inc(i)), r, z, slots.app(ss, more, U32.inc(i), r, z))
    case Con{+s, +rest} Con{+t, +more}:
      slots.app.if(Lk.Slot.is_same(s, t), t, i, Lk.Slots.puts(rest, more, U32.inc(i), r), Re.Puts(rest, more, U32.inc(i)), r, z, slots.app(rest, more, U32.inc(i), r, z))

def tree.app.node(+e: Nat, +t: Lk.Pages, +u: Lk.Pages, +l: Lk.Changes, +h: Lk.Changes, +a: U32, +y: Lk.Layout, +r: Rest(), +z: Lk.Func,
  x: {Me.Last(Lk.Pages.puts(e, Lk.Pages.lo(t), Lk.Pages.lo(u), l, a, y, Lk.Pages.puts(e, Lk.Pages.hi(t), Lk.Pages.hi(u), h, U32.add(a, U32.shln(1, e)), y, r)), z) ==
       E.First(U32, Me.Last(Lk.Pages.puts(e, Lk.Pages.hi(t), Lk.Pages.hi(u), h, U32.add(a, U32.shln(1, e)), y, r), z), Me.Last(Lk.Pages.puts(e, Lk.Pages.lo(t), Lk.Pages.lo(u), l, a, y, Nil{}), z)) : Re.Where()},
  w: {Me.Last(Lk.Pages.puts(e, Lk.Pages.lo(t), Lk.Pages.lo(u), l, a, y, Lk.Pages.puts(e, Lk.Pages.hi(t), Lk.Pages.hi(u), h, U32.add(a, U32.shln(1, e)), y, Nil{})), z) ==
       E.First(U32, Me.Last(Lk.Pages.puts(e, Lk.Pages.hi(t), Lk.Pages.hi(u), h, U32.add(a, U32.shln(1, e)), y, Nil{}), z), Me.Last(Lk.Pages.puts(e, Lk.Pages.lo(t), Lk.Pages.lo(u), l, a, y, Nil{}), z)) : Re.Where()},
  v: {Me.Last(Lk.Pages.puts(e, Lk.Pages.hi(t), Lk.Pages.hi(u), h, U32.add(a, U32.shln(1, e)), y, r), z) == E.First(U32, Me.Last(r, z), Me.Last(Lk.Pages.puts(e, Lk.Pages.hi(t), Lk.Pages.hi(u), h, U32.add(a, U32.shln(1, e)), y, Nil{}), z)) : Re.Where()}) ->
  {Me.Last(Lk.Pages.puts(e, Lk.Pages.lo(t), Lk.Pages.lo(u), l, a, y, Lk.Pages.puts(e, Lk.Pages.hi(t), Lk.Pages.hi(u), h, U32.add(a, U32.shln(1, e)), y, r)), z) ==
    E.First(U32, Me.Last(r, z), Me.Last(Lk.Pages.puts(e, Lk.Pages.lo(t), Lk.Pages.lo(u), l, a, y, Lk.Pages.puts(e, Lk.Pages.hi(t), Lk.Pages.hi(u), h, U32.add(a, U32.shln(1, e)), y, Nil{})), z)) : Re.Where()}:
  +t2 = Lk.Pages.puts(e, Lk.Pages.hi(t), Lk.Pages.hi(u), h, U32.add(a, U32.shln(1, e)), y, r)
  +t1 = Lk.Pages.puts(e, Lk.Pages.hi(t), Lk.Pages.hi(u), h, U32.add(a, U32.shln(1, e)), y, Nil{})
  +ll = Me.Last(Lk.Pages.puts(e, Lk.Pages.lo(t), Lk.Pages.lo(u), l, a, y, Nil{}), z)
  +hh = Me.Last(t1, z)
  +hr = Me.Last(t2, z)
  +xr = Me.Last(Lk.Pages.puts(e, Lk.Pages.lo(t), Lk.Pages.lo(u), l, a, y, t2), z)
  +xn = Me.Last(Lk.Pages.puts(e, Lk.Pages.lo(t), Lk.Pages.lo(u), l, a, y, t1), z)
  %Equal.sym(Re.Where(), xn, E.First(U32, hh, ll), w) : {xr == E.First(U32, Me.Last(r, z), _) : Re.Where()}
  %E.or.assoc(U32, Me.Last(r, z), hh, ll) : {xr == _ : Re.Where()}
  %v : {xr == E.First(U32, _, ll) : Re.Where()}
  x

def tree.app(d: Nat, +t: Lk.Pages, +u: Lk.Pages, cs: Lk.Changes, +a: U32, +y: Lk.Layout, +r: Rest(), +z: Lk.Func) -> {Me.Last(Lk.Pages.puts(d, t, u, cs, a, y, r), z) == E.First(U32, Me.Last(r, z), Me.Last(Lk.Pages.puts(d, t, u, cs, a, y, Nil{}), z)) : Re.Where()}:
  match d cs:
    case _ Lk.Changes.none{}:
      Equal.sym(Re.Where(), E.First(U32, Me.Last(r, z), None{}), Me.Last(r, z), E.or.none(U32, Me.Last(r, z)))
    case 0n Lk.Changes.page{_}:
      slots.app(Its(t), Its(u), Lk.Layout.at(y, a), r, z)
    case 0n Lk.Changes.node{_, _}:
      slots.app(Its(t), Its(u), Lk.Layout.at(y, a), r, z)
    case 1n++e Lk.Changes.page{_}:
      +t1: Lk.Changes = Lk.Changes.none{}
      tree.app.node(e, t, u, t1, t1, a, y, r, z,
        tree.app(e, Lk.Pages.lo(t), Lk.Pages.lo(u), t1, a, y, Lk.Pages.puts(e, Lk.Pages.hi(t), Lk.Pages.hi(u), t1, U32.add(a, U32.shln(1, e)), y, r), z),
        tree.app(e, Lk.Pages.lo(t), Lk.Pages.lo(u), t1, a, y, Lk.Pages.puts(e, Lk.Pages.hi(t), Lk.Pages.hi(u), t1, U32.add(a, U32.shln(1, e)), y, Nil{}), z),
        tree.app(e, Lk.Pages.hi(t), Lk.Pages.hi(u), t1, U32.add(a, U32.shln(1, e)), y, r, z))
    case 1n++e Lk.Changes.node{+l, +h}:
      tree.app.node(e, t, u, l, h, a, y, r, z,
        tree.app(e, Lk.Pages.lo(t), Lk.Pages.lo(u), l, a, y, Lk.Pages.puts(e, Lk.Pages.hi(t), Lk.Pages.hi(u), h, U32.add(a, U32.shln(1, e)), y, r), z),
        tree.app(e, Lk.Pages.lo(t), Lk.Pages.lo(u), l, a, y, Lk.Pages.puts(e, Lk.Pages.hi(t), Lk.Pages.hi(u), h, U32.add(a, U32.shln(1, e)), y, Nil{}), z),
        tree.app(e, Lk.Pages.hi(t), Lk.Pages.hi(u), h, U32.add(a, U32.shln(1, e)), y, r, z))

def FewT(d: Nat, +t: Lk.Pages, +z: Lk.Func) -> Data:
  K.Yes(Nat.is_le(TTimes(d, t, z), 1n))

# the same for a node of two pages
def rel.pair(+e: Nat, +t: Lk.Pages, +l: Lk.Changes, +h: Lk.Changes, +ul: Lk.Pages, +uh: Lk.Pages, +a: U32, +y: Lk.Layout, +z: Lk.Func,
  ho: FewT(1n+e, t, z), hn: FewT(1n+e, Lk.Pages.pair(ul, uh), z),
  x: FewT(e, ul, z) -> Re.Rel(Me.Last(Lk.Pages.puts(e, Lk.Pages.lo(t), ul, l, a, y, Nil{}), z), TAt(e, ul, a, y, z), TAt(e, Lk.Pages.lo(t), a, y, z)),
  v: FewT(e, uh, z) -> Re.Rel(Me.Last(Lk.Pages.puts(e, Lk.Pages.hi(t), uh, h, U32.add(a, U32.shln(1, e)), y, Nil{}), z), TAt(e, uh, U32.add(a, U32.shln(1, e)), y, z), TAt(e, Lk.Pages.hi(t), U32.add(a, U32.shln(1, e)), y, z))) ->
  Re.Rel(Me.Last(Lk.Pages.puts(e, Lk.Pages.lo(t), Lk.Pages.lo(Lk.Pages.pair(ul, uh)), l, a, y, Lk.Pages.puts(e, Lk.Pages.hi(t), Lk.Pages.hi(Lk.Pages.pair(ul, uh)), h, U32.add(a, U32.shln(1, e)), y, Nil{})), z),
    TAt(1n+e, Lk.Pages.pair(ul, uh), a, y, z), TAt(1n+e, t, a, y, z)):
  -t6 = TAt(1n+e, t, a, y, z)
  +t4 = TAt(e, ul, a, y, z)
  +t3 = Lk.Pages.hi(t)
  -t2 = Lk.Pages.pair(ul, uh)
  +t1 = Lk.Pages.lo(t)
  +t5 = Me.Last(Lk.Pages.puts(e, t1, ul, l, a, y, Nil{}), z)
  +b = U32.add(a, U32.shln(1, e))
  +el = R.pair.lo(ul, uh)
  +eh = R.pair.hi(ul, uh)
  +hs = {(%el : K.Yes(Nat.is_le(Nat.add(TTimes(e, _, z), TTimes(e, uh, z)), 1n)); (%eh : K.Yes(Nat.is_le(Nat.add(TTimes(e, Lk.Pages.lo(t2), z), TTimes(e, _, z)), 1n)); hn)) :
          K.Yes(Nat.is_le(Nat.add(TTimes(e, ul, z), TTimes(e, uh, z)), 1n))}
  %Equal.sym(Lk.Pages, Lk.Pages.lo(t2), ul, el) :
    Re.Rel(Me.Last(Lk.Pages.puts(e, t1, _, l, a, y, Lk.Pages.puts(e, t3, Lk.Pages.hi(t2), h, b, y, Nil{})), z),
      E.First(U32, TAt(e, _, a, y, z), TAt(e, Lk.Pages.hi(t2), b, y, z)), t6)
  %Equal.sym(Lk.Pages, Lk.Pages.hi(t2), uh, eh) :
    Re.Rel(Me.Last(Lk.Pages.puts(e, t1, ul, l, a, y, Lk.Pages.puts(e, t3, _, h, b, y, Nil{})), z), E.First(U32, t4, TAt(e, _, b, y, z)), t6)
  (+b2 = U32.add(a, U32.shln(1, e)); +r = Lk.Pages.puts(e, t3, uh, h, b2, y, Nil{}); %Equal.sym(Re.Where(), Me.Last(Lk.Pages.puts(e, t1, ul, l, a, y, r), z), E.First(U32, Me.Last(r, z), t5), tree.app(e, t1, ul, l, a, y, r, z)) : Re.Rel(_, E.First(U32, t4, TAt(e, uh, b2, y, z)), t6); Re.both(t5, Me.Last(r, z), t4, TAt(e, uh, b2, y, z), TAt(e, t1, a, y, z), TAt(e, t3, b2, y, z), x(A.le.left(TTimes(e, ul, z), TTimes(e, uh, z), 1n, hs)), v(A.le.back(TTimes(e, ul, z), TTimes(e, uh, z), 1n, hs)), once.of(TTimes(e, ul, z), TTimes(e, uh, z), t4, TAt(e, uh, b2, y, z), g => tat.none(e, ul, a, y, z, g), g => tat.none(e, uh, b2, y, z, g), hs), once.of(TTimes(e, t1, z), TTimes(e, t3, z), TAt(e, t1, a, y, z), TAt(e, t3, b2, y, z), g => tat.none(e, t1, a, y, z, g), g => tat.none(e, t3, b2, y, z, g), ho)))

# FACT: the numbers that the pages give in a step. n: how many pages there are then
def tree.rel(d: Nat, +t: Lk.Pages, cs: Lk.Changes, +n: Nat, +a: U32, +y: Lk.Layout, +deep: Nat, +z: Lk.Func, +ho: FewT(d, t, z), +hn: FewT(d, Lk.Pages.change(d, t, cs, n, a, y, deep), z)) ->
  Re.Rel(Me.Last(Lk.Pages.puts(d, t, Lk.Pages.change(d, t, cs, n, a, y, deep), cs, a, y, Nil{}), z), TAt(d, Lk.Pages.change(d, t, cs, n, a, y, deep), a, y, z), TAt(d, t, a, y, z)):
  match d cs:
    case 0n Lk.Changes.none{}:
      Re.rel.same(Re.At(Its(t), Lk.Layout.at(y, a), z))
    case 1n++e Lk.Changes.none{}:
      Re.rel.same(TAt(1n+e, t, a, y, z))
    case 0n Lk.Changes.page{+xs}:
      Re.pair(Its(t), Its(Lk.Pages.leaf(n, Lk.Funcs.edit(xs, Lk.Pages.funcs(t)), a, y, deep)), Lk.Layout.at(y, a), z, ho, hn)
    case 0n Lk.Changes.node{_, _}:
      Re.pair(Its(t), Its(Lk.Pages.leaf(n, Lk.Pages.funcs(t), a, y, deep)), Lk.Layout.at(y, a), z, ho, hn)
    case 1n++e Lk.Changes.page{_}:
      +t1: Lk.Changes = Lk.Changes.none{}
      rel.pair(e, t, t1, t1, Lk.Pages.change(e, Lk.Pages.lo(t), t1, n, a, y, deep), Lk.Pages.change(e, Lk.Pages.hi(t), t1, Nat.sub(n, Lk.Pages.half(e)), U32.add(a, U32.shln(1, e)), y, deep), a, y, z, ho, hn,
        g => tree.rel(e, Lk.Pages.lo(t), t1, n, a, y, deep, z, A.le.left(TTimes(e, Lk.Pages.lo(t), z), TTimes(e, Lk.Pages.hi(t), z), 1n, ho), g),
        g => tree.rel(e, Lk.Pages.hi(t), t1, Nat.sub(n, Lk.Pages.half(e)), U32.add(a, U32.shln(1, e)), y, deep, z, A.le.back(TTimes(e, Lk.Pages.lo(t), z), TTimes(e, Lk.Pages.hi(t), z), 1n, ho), g))
    case 1n++e Lk.Changes.node{+l, +h}:
      rel.pair(e, t, l, h, Lk.Pages.change(e, Lk.Pages.lo(t), l, n, a, y, deep), Lk.Pages.change(e, Lk.Pages.hi(t), h, Nat.sub(n, Lk.Pages.half(e)), U32.add(a, U32.shln(1, e)), y, deep), a, y, z, ho, hn,
        g => tree.rel(e, Lk.Pages.lo(t), l, n, a, y, deep, z, A.le.left(TTimes(e, Lk.Pages.lo(t), z), TTimes(e, Lk.Pages.hi(t), z), 1n, ho), g),
        g => tree.rel(e, Lk.Pages.hi(t), h, Nat.sub(n, Lk.Pages.half(e)), U32.add(a, U32.shln(1, e)), y, deep, z, A.le.back(TTimes(e, Lk.Pages.lo(t), z), TTimes(e, Lk.Pages.hi(t), z), 1n, ho), g))
