# Link: the numbers of all functions
# ==================================
#
# TAt is the number of a function in the pages of a program. After a step the pages give
# new numbers as num_rel says (tree.rel).

import Base
import ../../Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../shared/wasm/kit.bend as K
import ../impl.bend as Lk
import ../numbers.bend as Nb
import ./num_order.bend as O
import ./num_sorted.bend as S
import ./num_func.bend as F
import ./num_reg.bend as G
import ./num_edit.bend as E
import ./num_tree.bend as R
import ./num_cells.bend as C
import ./num_mem.bend as Me
import ./num_moving.bend as V
import ./num_rel.bend as Re
import ./num_state.bend as St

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

def add.zero.l(a: Nat, -b: Nat, h: {Nat.add(a, b) == 0n : Nat}) -> {a == 0n : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      K.zero.succ({1n+p == 0n : Nat}, Nat.add(p, b), Equal.sym(Nat, 1n+Nat.add(p, b), 0n, h))

def add.zero.r(a: Nat, -b: Nat, h: {Nat.add(a, b) == 0n : Nat}) -> {b == 0n : Nat}:
  match a:
    case 0n:
      h
    case 1n+p:
      K.zero.succ({b == 0n : Nat}, Nat.add(p, b), Equal.sym(Nat, 1n+Nat.add(p, b), 0n, h))

def tat.none(d: Nat, +t: Lk.Pages, +a: U32, +y: Lk.Layout, +z: Lk.Func, +h: {TTimes(d, t, z) == 0n : Nat}) -> {TAt(d, t, a, y, z) == None{} : Re.Where()}:
  match d:
    case 0n:
      Re.at.none(Its(t), Lk.Layout.at(y, a), z, h)
    case 1n++e:
      %Equal.sym(Re.Where(), TAt(e, Lk.Pages.lo(t), a, y, z), None{}, tat.none(e, Lk.Pages.lo(t), a, y, z, add.zero.l(TTimes(e, Lk.Pages.lo(t), z), TTimes(e, Lk.Pages.hi(t), z), h))) : {E.First(U32, _, TAt(e, Lk.Pages.hi(t), U32.add(a, U32.shln(1, e)), y, z)) == None{} : Re.Where()}
      tat.none(e, Lk.Pages.hi(t), U32.add(a, U32.shln(1, e)), y, z, add.zero.r(TTimes(e, Lk.Pages.lo(t), z), TTimes(e, Lk.Pages.hi(t), z), h))

def once.none(x: Re.Where()) -> Re.Once(x, None{}):
  match x:
    case Some{_}:
      Unit{}
    case None{}:
      Unit{}

# two parts with at most one of them
def once.of(m: Nat, n: Nat, +x: Re.Where(), +y: Re.Where(), hx: {m == 0n : Nat} -> {x == None{} : Re.Where()}, hy: {n == 0n : Nat} -> {y == None{} : Re.Where()}, h: {Nat.is_le(Nat.add(m, n), 1n) == True{} : Bool}) -> Re.Once(x, y):
  match m n:
    case 0n _:
      %Equal.sym(Re.Where(), x, None{}, hx({==})) : Re.Once(_, y)
      Unit{}
    case 1n+_ 0n:
      %Equal.sym(Re.Where(), y, None{}, hy({==})) : Re.Once(x, _)
      once.none(x)
    case 1n+p 1n+q:
      K.ff(Re.Once(x, y), {(%K.add.succ(p, q) : {Nat.is_le(1n+_, 1n) == True{} : Bool}; h) : {Nat.is_le(1n+(1n+Nat.add(p, q)), 1n) == True{} : Bool}})

def le.l(a: Nat, +b: Nat, h: {Nat.is_le(Nat.add(a, b), 1n) == True{} : Bool}) -> {Nat.is_le(a, 1n) == True{} : Bool}:
  +c = a
  K.le.trans(c, Nat.add(c, b), 1n, K.le.add(c, b), h)

def le.r(+a: Nat, +b: Nat, h: {Nat.is_le(Nat.add(a, b), 1n) == True{} : Bool}) -> {Nat.is_le(b, 1n) == True{} : Bool}:
  le.l(b, a, (%K.add.comm(a, b) : {Nat.is_le(_, 1n) == True{} : Bool}; h))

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
    case Nil{} Nil{}:
      Equal.sym(Re.Where(), E.First(U32, Me.Last(r, z), None{}), Me.Last(r, z), E.or.none(U32, Me.Last(r, z)))
    case Con{_, _} Nil{}:
      Equal.sym(Re.Where(), E.First(U32, Me.Last(r, z), None{}), Me.Last(r, z), E.or.none(U32, Me.Last(r, z)))
    case Nil{} Con{+t, +more}:
      slots.app.if(False{}, t, i, Lk.Slots.puts(Nil{}, more, U32.inc(i), r), Re.Puts(Nil{}, more, U32.inc(i)), r, z, slots.app(Nil{}, more, U32.inc(i), r, z))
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
  +ll = Me.Last(Lk.Pages.puts(e, Lk.Pages.lo(t), Lk.Pages.lo(u), l, a, y, Nil{}), z)
  +hh = Me.Last(Lk.Pages.puts(e, Lk.Pages.hi(t), Lk.Pages.hi(u), h, U32.add(a, U32.shln(1, e)), y, Nil{}), z)
  +hr = Me.Last(Lk.Pages.puts(e, Lk.Pages.hi(t), Lk.Pages.hi(u), h, U32.add(a, U32.shln(1, e)), y, r), z)
  +xr = Me.Last(Lk.Pages.puts(e, Lk.Pages.lo(t), Lk.Pages.lo(u), l, a, y, Lk.Pages.puts(e, Lk.Pages.hi(t), Lk.Pages.hi(u), h, U32.add(a, U32.shln(1, e)), y, r)), z)
  +xn = Me.Last(Lk.Pages.puts(e, Lk.Pages.lo(t), Lk.Pages.lo(u), l, a, y, Lk.Pages.puts(e, Lk.Pages.hi(t), Lk.Pages.hi(u), h, U32.add(a, U32.shln(1, e)), y, Nil{})), z)
  Equal.trans(Re.Where(), xr, E.First(U32, hr, ll), E.First(U32, Me.Last(r, z), xn), x,
    Equal.trans(Re.Where(), E.First(U32, hr, ll), E.First(U32, E.First(U32, Me.Last(r, z), hh), ll), E.First(U32, Me.Last(r, z), xn), Equal.cong(Re.Where(), Re.Where(), m => E.First(U32, m, ll), hr, E.First(U32, Me.Last(r, z), hh), v),
      Equal.trans(Re.Where(), E.First(U32, E.First(U32, Me.Last(r, z), hh), ll), E.First(U32, Me.Last(r, z), E.First(U32, hh, ll)), E.First(U32, Me.Last(r, z), xn), E.or.assoc(U32, Me.Last(r, z), hh, ll),
        Equal.cong(Re.Where(), Re.Where(), m => E.First(U32, Me.Last(r, z), m), E.First(U32, hh, ll), xn, Equal.sym(Re.Where(), xn, E.First(U32, hh, ll), w)))))

def tree.app(d: Nat, +t: Lk.Pages, +u: Lk.Pages, cs: Lk.Changes, +a: U32, +y: Lk.Layout, +r: Rest(), +z: Lk.Func) -> {Me.Last(Lk.Pages.puts(d, t, u, cs, a, y, r), z) == E.First(U32, Me.Last(r, z), Me.Last(Lk.Pages.puts(d, t, u, cs, a, y, Nil{}), z)) : Re.Where()}:
  match d cs:
    case 0n Lk.Changes.none{}:
      Equal.sym(Re.Where(), E.First(U32, Me.Last(r, z), None{}), Me.Last(r, z), E.or.none(U32, Me.Last(r, z)))
    case 1n+_ Lk.Changes.none{}:
      Equal.sym(Re.Where(), E.First(U32, Me.Last(r, z), None{}), Me.Last(r, z), E.or.none(U32, Me.Last(r, z)))
    case 0n Lk.Changes.page{_}:
      slots.app(Its(t), Its(u), Lk.Layout.at(y, a), r, z)
    case 0n Lk.Changes.node{_, _}:
      slots.app(Its(t), Its(u), Lk.Layout.at(y, a), r, z)
    case 1n++e Lk.Changes.page{_}:
      tree.app.node(e, t, u, Lk.Changes.none{}, Lk.Changes.none{}, a, y, r, z,
        tree.app(e, Lk.Pages.lo(t), Lk.Pages.lo(u), Lk.Changes.none{}, a, y, Lk.Pages.puts(e, Lk.Pages.hi(t), Lk.Pages.hi(u), Lk.Changes.none{}, U32.add(a, U32.shln(1, e)), y, r), z),
        tree.app(e, Lk.Pages.lo(t), Lk.Pages.lo(u), Lk.Changes.none{}, a, y, Lk.Pages.puts(e, Lk.Pages.hi(t), Lk.Pages.hi(u), Lk.Changes.none{}, U32.add(a, U32.shln(1, e)), y, Nil{}), z),
        tree.app(e, Lk.Pages.hi(t), Lk.Pages.hi(u), Lk.Changes.none{}, U32.add(a, U32.shln(1, e)), y, r, z))
    case 1n++e Lk.Changes.node{+l, +h}:
      tree.app.node(e, t, u, l, h, a, y, r, z,
        tree.app(e, Lk.Pages.lo(t), Lk.Pages.lo(u), l, a, y, Lk.Pages.puts(e, Lk.Pages.hi(t), Lk.Pages.hi(u), h, U32.add(a, U32.shln(1, e)), y, r), z),
        tree.app(e, Lk.Pages.lo(t), Lk.Pages.lo(u), l, a, y, Lk.Pages.puts(e, Lk.Pages.hi(t), Lk.Pages.hi(u), h, U32.add(a, U32.shln(1, e)), y, Nil{}), z),
        tree.app(e, Lk.Pages.hi(t), Lk.Pages.hi(u), h, U32.add(a, U32.shln(1, e)), y, r, z))

def FewT(d: Nat, +t: Lk.Pages, +z: Lk.Func) -> Data:
  {Nat.is_le(TTimes(d, t, z), 1n) == True{} : Bool}

# two sides
def rel.node(+e: Nat, +t: Lk.Pages, +l: Lk.Changes, +h: Lk.Changes, +ul: Lk.Pages, +uh: Lk.Pages, +a: U32, +y: Lk.Layout, +z: Lk.Func,
  ho: FewT(1n+e, t, z), hn: {Nat.is_le(Nat.add(TTimes(e, ul, z), TTimes(e, uh, z)), 1n) == True{} : Bool},
  x: Re.Rel(Me.Last(Lk.Pages.puts(e, Lk.Pages.lo(t), ul, l, a, y, Nil{}), z), TAt(e, ul, a, y, z), TAt(e, Lk.Pages.lo(t), a, y, z)),
  v: Re.Rel(Me.Last(Lk.Pages.puts(e, Lk.Pages.hi(t), uh, h, U32.add(a, U32.shln(1, e)), y, Nil{}), z), TAt(e, uh, U32.add(a, U32.shln(1, e)), y, z), TAt(e, Lk.Pages.hi(t), U32.add(a, U32.shln(1, e)), y, z))) ->
  Re.Rel(Me.Last(Lk.Pages.puts(e, Lk.Pages.lo(t), ul, l, a, y, Lk.Pages.puts(e, Lk.Pages.hi(t), uh, h, U32.add(a, U32.shln(1, e)), y, Nil{})), z),
    E.First(U32, TAt(e, ul, a, y, z), TAt(e, uh, U32.add(a, U32.shln(1, e)), y, z)), TAt(1n+e, t, a, y, z)):
  +b = U32.add(a, U32.shln(1, e))
  +r = Lk.Pages.puts(e, Lk.Pages.hi(t), uh, h, b, y, Nil{})
  %Equal.sym(Re.Where(), Me.Last(Lk.Pages.puts(e, Lk.Pages.lo(t), ul, l, a, y, r), z), E.First(U32, Me.Last(r, z), Me.Last(Lk.Pages.puts(e, Lk.Pages.lo(t), ul, l, a, y, Nil{}), z)), tree.app(e, Lk.Pages.lo(t), ul, l, a, y, r, z)) :
    Re.Rel(_, E.First(U32, TAt(e, ul, a, y, z), TAt(e, uh, b, y, z)), TAt(1n+e, t, a, y, z))
  Re.both(Me.Last(Lk.Pages.puts(e, Lk.Pages.lo(t), ul, l, a, y, Nil{}), z), Me.Last(r, z), TAt(e, ul, a, y, z), TAt(e, uh, b, y, z), TAt(e, Lk.Pages.lo(t), a, y, z), TAt(e, Lk.Pages.hi(t), b, y, z), x, v,
    once.of(TTimes(e, ul, z), TTimes(e, uh, z), TAt(e, ul, a, y, z), TAt(e, uh, b, y, z), g => tat.none(e, ul, a, y, z, g), g => tat.none(e, uh, b, y, z, g), hn),
    once.of(TTimes(e, Lk.Pages.lo(t), z), TTimes(e, Lk.Pages.hi(t), z), TAt(e, Lk.Pages.lo(t), a, y, z), TAt(e, Lk.Pages.hi(t), b, y, z), g => tat.none(e, Lk.Pages.lo(t), a, y, z, g), g => tat.none(e, Lk.Pages.hi(t), b, y, z, g), ho))

# the same for a node of two pages
def rel.pair(+e: Nat, +t: Lk.Pages, +l: Lk.Changes, +h: Lk.Changes, +ul: Lk.Pages, +uh: Lk.Pages, +a: U32, +y: Lk.Layout, +z: Lk.Func,
  ho: FewT(1n+e, t, z), hn: FewT(1n+e, Lk.Pages.pair(ul, uh), z),
  x: FewT(e, ul, z) -> Re.Rel(Me.Last(Lk.Pages.puts(e, Lk.Pages.lo(t), ul, l, a, y, Nil{}), z), TAt(e, ul, a, y, z), TAt(e, Lk.Pages.lo(t), a, y, z)),
  v: FewT(e, uh, z) -> Re.Rel(Me.Last(Lk.Pages.puts(e, Lk.Pages.hi(t), uh, h, U32.add(a, U32.shln(1, e)), y, Nil{}), z), TAt(e, uh, U32.add(a, U32.shln(1, e)), y, z), TAt(e, Lk.Pages.hi(t), U32.add(a, U32.shln(1, e)), y, z))) ->
  Re.Rel(Me.Last(Lk.Pages.puts(e, Lk.Pages.lo(t), Lk.Pages.lo(Lk.Pages.pair(ul, uh)), l, a, y, Lk.Pages.puts(e, Lk.Pages.hi(t), Lk.Pages.hi(Lk.Pages.pair(ul, uh)), h, U32.add(a, U32.shln(1, e)), y, Nil{})), z),
    TAt(1n+e, Lk.Pages.pair(ul, uh), a, y, z), TAt(1n+e, t, a, y, z)):
  +b = U32.add(a, U32.shln(1, e))
  +el = R.pair.lo(ul, uh)
  +eh = R.pair.hi(ul, uh)
  +hs = {(%el : {Nat.is_le(Nat.add(TTimes(e, _, z), TTimes(e, uh, z)), 1n) == True{} : Bool}; (%eh : {Nat.is_le(Nat.add(TTimes(e, Lk.Pages.lo(Lk.Pages.pair(ul, uh)), z), TTimes(e, _, z)), 1n) == True{} : Bool}; hn)) :
          {Nat.is_le(Nat.add(TTimes(e, ul, z), TTimes(e, uh, z)), 1n) == True{} : Bool}}
  %Equal.sym(Lk.Pages, Lk.Pages.lo(Lk.Pages.pair(ul, uh)), ul, el) :
    Re.Rel(Me.Last(Lk.Pages.puts(e, Lk.Pages.lo(t), _, l, a, y, Lk.Pages.puts(e, Lk.Pages.hi(t), Lk.Pages.hi(Lk.Pages.pair(ul, uh)), h, b, y, Nil{})), z),
      E.First(U32, TAt(e, _, a, y, z), TAt(e, Lk.Pages.hi(Lk.Pages.pair(ul, uh)), b, y, z)), TAt(1n+e, t, a, y, z))
  %Equal.sym(Lk.Pages, Lk.Pages.hi(Lk.Pages.pair(ul, uh)), uh, eh) :
    Re.Rel(Me.Last(Lk.Pages.puts(e, Lk.Pages.lo(t), ul, l, a, y, Lk.Pages.puts(e, Lk.Pages.hi(t), _, h, b, y, Nil{})), z), E.First(U32, TAt(e, ul, a, y, z), TAt(e, _, b, y, z)), TAt(1n+e, t, a, y, z))
  rel.node(e, t, l, h, ul, uh, a, y, z, ho, hs, x(le.l(TTimes(e, ul, z), TTimes(e, uh, z), hs)), v(le.r(TTimes(e, ul, z), TTimes(e, uh, z), hs)))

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
      rel.pair(e, t, Lk.Changes.none{}, Lk.Changes.none{}, Lk.Pages.change(e, Lk.Pages.lo(t), Lk.Changes.none{}, n, a, y, deep), Lk.Pages.change(e, Lk.Pages.hi(t), Lk.Changes.none{}, Nat.sub(n, Lk.Pages.half(e)), U32.add(a, U32.shln(1, e)), y, deep), a, y, z, ho, hn,
        g => tree.rel(e, Lk.Pages.lo(t), Lk.Changes.none{}, n, a, y, deep, z, le.l(TTimes(e, Lk.Pages.lo(t), z), TTimes(e, Lk.Pages.hi(t), z), ho), g),
        g => tree.rel(e, Lk.Pages.hi(t), Lk.Changes.none{}, Nat.sub(n, Lk.Pages.half(e)), U32.add(a, U32.shln(1, e)), y, deep, z, le.r(TTimes(e, Lk.Pages.lo(t), z), TTimes(e, Lk.Pages.hi(t), z), ho), g))
    case 1n++e Lk.Changes.node{+l, +h}:
      rel.pair(e, t, l, h, Lk.Pages.change(e, Lk.Pages.lo(t), l, n, a, y, deep), Lk.Pages.change(e, Lk.Pages.hi(t), h, Nat.sub(n, Lk.Pages.half(e)), U32.add(a, U32.shln(1, e)), y, deep), a, y, z, ho, hn,
        g => tree.rel(e, Lk.Pages.lo(t), l, n, a, y, deep, z, le.l(TTimes(e, Lk.Pages.lo(t), z), TTimes(e, Lk.Pages.hi(t), z), ho), g),
        g => tree.rel(e, Lk.Pages.hi(t), h, Nat.sub(n, Lk.Pages.half(e)), U32.add(a, U32.shln(1, e)), y, deep, z, le.r(TTimes(e, Lk.Pages.lo(t), z), TTimes(e, Lk.Pages.hi(t), z), ho), g))
