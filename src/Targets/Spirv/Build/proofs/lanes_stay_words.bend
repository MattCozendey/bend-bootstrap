# The words that a pass touches on the view of its lane, and the zones
# ====================================================================
#
# One step for all kinds of passes. The owner of a kind lists the words that his pass touches on the view v of the lane (Listed): js of control and ks of the cells are those that it writes, as in J.Writes of ./lanes_jumps.bend, rs and hs
# those that it reads. That js and ks are in the zones he needs anyway, for `keeps` of ./lanes_turn_keeps.bend. LEMMA pass: then the pass on the buffers stays in the zones, when these also let the lane read rs and hs, the program and its
# arrays. J.Writes alone does not say this: it is about what is different afterwards, and a write of the word that was there is a write for another lane too.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/shared/tree.bend as Tr
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/group.bend as G
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slice_touched.bend as Sl
import ../../Machine/proofs/touched_there.bend as Th
import ../../Machine/proofs/together_marks.bend as Mz
import ../../Machine/proofs/turn_touches.bend as Tt
import ../../Machine/proofs/group_turn.bend as Gt
import ./lanes_jumps.bend as J

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Js() -> Data:
  List<&2, U32>

# What a pass touches on the view
# -------------------------------

# flat: whether the pass may touch the arrays, which are of the first lane
def Touch.listed(t: T.Touch, flat: Bool, +js: Js(), +ks: Js(), +rs: Js(), +hs: Js()) -> Data:
  match t:
    case T.Touch{True{}, +b, +i}:
      Gc.Alt(Gc.And({b == 0 : U32}, J.Word.in(js, i)), Gc.Alt(Gc.And({b == 1 : U32}, J.Word.in(ks, i)), Gc.And({b == 2 : U32}, Yes(flat))))
    case T.Touch{False{}, +b, +i}:
      Gc.Alt(Gc.And({b == 0 : U32}, J.Word.in(rs, i)), Gc.Alt(Gc.And({b == 1 : U32}, J.Word.in(hs, i)), Gc.Alt(Gc.And({b == 2 : U32}, Yes(flat)), {b == 3 : U32})))

def Listed(ts: T.Touches(), +flat: Bool, +js: Js(), +ks: Js(), +rs: Js(), +hs: Js()) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{+t, rest}:
      Gc.And(Touch.listed(t, flat, js, ks, rs, hs), Listed(rest, flat, js, ks, rs, hs))

# two passes one after the other, or two parts of one
def both(xs: T.Touches(), +ys: T.Touches(), +flat: Bool, +js: Js(), +ks: Js(), +rs: Js(), +hs: Js(), h: Listed(xs, flat, js, ks, rs, hs), g: Listed(ys, flat, js, ks, rs, hs)) -> Listed(T.Both(xs, ys), flat, js, ks, rs, hs):
  match xs h:
    case Nil{} _:
      g
    case Con{+t, +rest} Tuple{a, r}:
      (a, both(rest, ys, flat, js, ks, rs, hs, r, g))

# The zones
# ---------

# w: whether the words are written
def Control.in(js: Js(), +zs: Zo.Zones(), +w: Bool, +start: U32) -> Data:
  match js:
    case Nil{}:
      Unit
    case Con{j, rest}:
      Gc.And(Yes(Zo.Zones.have(zs, T.Touch{w, 0, U32.add(start, j)})), Control.in(rest, zs, w, start))

def Cells.in(ks: Js(), +zs: Zo.Zones(), +w: Bool) -> Data:
  match ks:
    case Nil{}:
      Unit
    case Con{j, rest}:
      Gc.And(Yes(Zo.Zones.have(zs, T.Touch{w, 1, j})), Cells.in(rest, zs, w))

# the zones have all words of the buffer b, which has n
def Buffer.in(+zs: Zo.Zones(), +w: Bool, +b: U32, +n: U32) -> Data:
  Yes(Tt.Zone.in(Zo.Zone{w, b, 0n, U32.to_nat(n)}, zs))

# the lane may read the program, and use the arrays when the pass does
def Shared.in(+zs: Zo.Zones(), +flat: Bool, +v: Mm.Buffers) -> Data:
  Gc.And(Hp.Ex(U32, n => Gc.And({W.Size(v, 3) == Some{n} : Maybe<&2, U32>}, Buffer.in(zs, False{}, 3, n))), Gc.Alt({flat == False{} : Bool}, Hp.Ex(U32, n => Gc.And({W.Size(v, 2) == Some{n} : Maybe<&2, U32>}, Buffer.in(zs, True{}, 2, n)))))

# a zone that may be written may be read
def read.zone(z: Zo.Zone, +b: U32, +i: U32, h: Yes(Zo.Zone.has(z, T.Touch{True{}, b, i}))) -> Yes(Zo.Zone.has(z, T.Touch{False{}, b, i})):
  match z:
    case Zo.Zone{True{}, +c, +a, +n}:
      h
    case Zo.Zone{False{}, +c, +a, +n}:
      K.ff(Yes(Zo.Zone.has(Zo.Zone{False{}, c, a, n}, T.Touch{False{}, b, i})), K.and.r(U32.is_eq(b, c), False{}, h))

def control.at(js: Js(), +zs: Zo.Zones(), +w: Bool, +start: U32, +i: U32, a: Control.in(js, zs, w, start), m: J.Word.in(js, i)) -> Yes(Zo.Zones.have(zs, T.Touch{w, 0, U32.add(start, i)})):
  match js a m:
    case Nil{} _ m:
      Empty.absurd(Yes(Zo.Zones.have(zs, T.Touch{w, 0, U32.add(start, i)})), m)
    case Con{+j, +rest} Tuple{x, r} Inl{e}:
      %Equal.sym(U32, i, j, e) : Yes(Zo.Zones.have(zs, T.Touch{w, 0, U32.add(start, _)}))
      x
    case Con{+j, +rest} Tuple{x, r} Inr{e}:
      control.at(rest, zs, w, start, i, r, e)

def cells.at(ks: Js(), +zs: Zo.Zones(), +w: Bool, +i: U32, a: Cells.in(ks, zs, w), m: J.Word.in(ks, i)) -> Yes(Zo.Zones.have(zs, T.Touch{w, 1, i})):
  match ks a m:
    case Nil{} _ m:
      Empty.absurd(Yes(Zo.Zones.have(zs, T.Touch{w, 1, i})), m)
    case Con{+j, +rest} Tuple{x, r} Inl{e}:
      %Equal.sym(U32, i, j, e) : Yes(Zo.Zones.have(zs, T.Touch{w, 1, _}))
      x
    case Con{+j, +rest} Tuple{x, r} Inr{e}:
      cells.at(rest, zs, w, i, r, e)

# a word that is there is before the end
def before(+v: Mm.Buffers, +w: Bool, +b: U32, +i: U32, +n: U32, +s: {W.Size(v, b) == Some{n} : Maybe<&2, U32>}, h: Yes(Th.There(T.Touch{w, b, i}, Mz.Sizes(v)))) -> Yes(Nat.is_lt(U32.to_nat(i), U32.to_nat(n))):
  +e : {Tr.Tree.get(U32, Mz.Sizes(v), b) == Some{n} : Maybe<&2, U32>} = Equal.trans(Maybe<&2, U32>, Tr.Tree.get(U32, Mz.Sizes(v), b), W.Size(v, b), Some{n}, Mz.size.at(v, b), s)
  Q.lt.nat(i, n, (%e : Yes(Th.Before(_, i)); h))

def whole(+zs: Zo.Zones(), +v: Mm.Buffers, +z: Bool, +w: Bool, +b: U32, +i: U32, +n: U32, +ok: Yes(Bool.not(w) || z), +s: {W.Size(v, b) == Some{n} : Maybe<&2, U32>}, t: Yes(Th.There(T.Touch{w, b, i}, Mz.Sizes(v))), h: Buffer.in(zs, z, b, n)) -> Yes(Zo.Zones.have(zs, T.Touch{w, b, i})):
  Tt.zone.in(zs, Zo.Zone{z, b, 0n, U32.to_nat(n)}, T.Touch{w, b, i}, h,
    K.and.i(U32.is_eq(b, b), (Bool.not(w) || z) && (Nat.is_le(0n, U32.to_nat(i)) && Nat.is_lt(U32.to_nat(i), U32.to_nat(n))), Q.eq.same(b),
      K.and.i(Bool.not(w) || z, Nat.is_le(0n, U32.to_nat(i)) && Nat.is_lt(U32.to_nat(i), U32.to_nat(n)), ok, K.and.i(Nat.is_le(0n, U32.to_nat(i)), Nat.is_lt(U32.to_nat(i), U32.to_nat(n)), K.le.of_zero(U32.to_nat(i)), before(v, w, b, i, n, s, t)))))

def program(+zs: Zo.Zones(), +flat: Bool, +v: Mm.Buffers, +i: U32, t: Yes(Th.There(T.Touch{False{}, 3, i}, Mz.Sizes(v))), h: Shared.in(zs, flat, v)) -> Yes(Zo.Zones.have(zs, T.Touch{False{}, 3, i})):
  ((+n, (+s, +z)), _) = h
  whole(zs, v, False{}, False{}, 3, i, n, {==}, s, t, z)

def ok(w: Bool) -> Yes(Bool.not(w) || True{}):
  match w:
    case True{}:
      {==}
    case False{}:
      {==}

def arrays(+zs: Zo.Zones(), +flat: Bool, +v: Mm.Buffers, +w: Bool, +i: U32, +f: Yes(flat), t: Yes(Th.There(T.Touch{w, 2, i}, Mz.Sizes(v))), h: Shared.in(zs, flat, v)) -> Yes(Zo.Zones.have(zs, T.Touch{w, 2, i})):
  match h:
    case Tuple{_, Inl{e}}:
      K.ft(Yes(Zo.Zones.have(zs, T.Touch{w, 2, i})), Equal.trans(Bool, True{}, flat, False{}, Equal.sym(Bool, flat, True{}, f), e))
    case Tuple{_, Inr{Tuple{+n, Tuple{+s, +z}}}}:
      whole(zs, v, True{}, w, 2, i, n, ok(w), s, t, z)

# The step
# --------

# what the zones let the lane do: write js and ks, read rs and hs, the program and its arrays
def Allowed(+zs: Zo.Zones(), +flat: Bool, +v: Mm.Buffers, +start: U32, +js: Js(), +ks: Js(), +rs: Js(), +hs: Js()) -> Data:
  Gc.And(Gc.And(Control.in(js, zs, True{}, start), Cells.in(ks, zs, True{})), Gc.And(Gc.And(Control.in(rs, zs, False{}, start), Cells.in(hs, zs, False{})), Shared.in(zs, flat, v)))

def move(+zs: Zo.Zones(), +w: Bool, +b: U32, +c: U32, +i: U32, +start: U32, +e: {b == c : U32}, h: Yes(Zo.Zones.have(zs, T.Touch{w, c, Sc.Slot(c, start, i)}))) -> Yes(Zo.Zones.have(zs, T.Touch{w, b, Sc.Slot(b, start, i)})):
  %Equal.sym(U32, b, c, e) : Yes(Zo.Zones.have(zs, T.Touch{w, _, Sc.Slot(_, start, i)}))
  h

def there.at(+v: Mm.Buffers, +w: Bool, +b: U32, +c: U32, +i: U32, +e: {b == c : U32}, h: Yes(Th.There(T.Touch{w, b, i}, Mz.Sizes(v)))) -> Yes(Th.There(T.Touch{w, c, i}, Mz.Sizes(v))):
  %e : Yes(Th.There(T.Touch{w, _, i}, Mz.Sizes(v)))
  h

def one(w: Bool, +b: U32, +i: U32, +zs: Zo.Zones(), +flat: Bool, +v: Mm.Buffers, +start: U32, +js: Js(), +ks: Js(), +rs: Js(), +hs: Js(), +t: Yes(Th.There(T.Touch{w, b, i}, Mz.Sizes(v))), l: Touch.listed(T.Touch{w, b, i}, flat, js, ks, rs, hs), a: Allowed(zs, flat, v, start, js, ks, rs, hs)) ->
  Yes(Zo.Zones.have(zs, T.Touch{w, b, Sc.Slot(b, start, i)})):
  match w t l a:
    case True{} t Inl{Tuple{+e, m}} Tuple{Tuple{x, _}, _}:
      move(zs, True{}, b, 0, i, start, e, control.at(js, zs, True{}, start, i, x, m))
    case True{} t Inr{Inl{Tuple{+e, m}}} Tuple{Tuple{_, x}, _}:
      move(zs, True{}, b, 1, i, start, e, cells.at(ks, zs, True{}, i, x, m))
    case True{} t Inr{Inr{Tuple{+e, +f}}} Tuple{_, Tuple{_, x}}:
      move(zs, True{}, b, 2, i, start, e, arrays(zs, flat, v, True{}, i, f, there.at(v, True{}, b, 2, i, e, t), x))
    case False{} t Inl{Tuple{+e, m}} Tuple{_, Tuple{Tuple{x, _}, _}}:
      move(zs, False{}, b, 0, i, start, e, control.at(rs, zs, False{}, start, i, x, m))
    case False{} t Inr{Inl{Tuple{+e, m}}} Tuple{_, Tuple{Tuple{_, x}, _}}:
      move(zs, False{}, b, 1, i, start, e, cells.at(hs, zs, False{}, i, x, m))
    case False{} t Inr{Inr{Inl{Tuple{+e, +f}}}} Tuple{_, Tuple{_, x}}:
      move(zs, False{}, b, 2, i, start, e, arrays(zs, flat, v, False{}, i, f, there.at(v, False{}, b, 2, i, e, t), x))
    case False{} t Inr{Inr{Inr{+e}}} Tuple{_, Tuple{_, x}}:
      move(zs, False{}, b, 3, i, start, e, program(zs, flat, v, i, there.at(v, False{}, b, 3, i, e, t), x))

def moved(ts: T.Touches(), +zs: Zo.Zones(), +flat: Bool, +v: Mm.Buffers, +start: U32, +js: Js(), +ks: Js(), +rs: Js(), +hs: Js(), t: Th.All.there(ts, Mz.Sizes(v)), l: Listed(ts, flat, js, ks, rs, hs), +a: Allowed(zs, flat, v, start, js, ks, rs, hs)) -> Zo.Inside(Sl.Moved(ts, start), zs):
  match ts t l:
    case Nil{} _ _:
      Unit{}
    case Con{T.Touch{+w, +b, +i}, +rest} Tuple{+t1, tr} Tuple{l1, lr}:
      (one(w, b, i, zs, flat, v, start, js, ks, rs, hs, t1, l1, a), moved(rest, zs, flat, v, start, js, ks, rs, hs, tr, lr, a))

# LEMMA. c: a code of the lane, as G.Group.pass() or a part of it; on the view v it goes to ws and u
def code(+c: Sh.Code, +n: U32, +vs: Js(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +ws: Js(), +u: Mm.Buffers, +zs: Zo.Zones(), +flat: Bool, +js: Js(), +ks: Js(), +rs: Js(), +hs: Js(), +f: Yes(Nm.fits(Nu.n32(), size)), +o: Yes(Sc.Code.is_local(c)), +base: Sc.Based(vs, start), +view: Sc.View(v, bs, start, size),
  +run: {Me.Code.run(c, 0, 0, 0, vs, v) == Some{Me.St{ws, u}} : Maybe<&2, Me.St>}, l: Listed(T.Code.touches(c, 0, 0, 0, vs, v), flat, js, ks, rs, hs), +a: Allowed(zs, flat, v, start, js, ks, rs, hs)) -> Zo.Inside(T.Code.touches(G.Group.slice(c), n, 0, 0, vs, bs), zs):
  +ts = T.Code.touches(c, 0, 0, 0, vs, v)
  %Equal.sym(T.Touches(), T.Code.touches(G.Group.slice(c), n, 0, 0, vs, bs), Sl.Moved(ts, start), Sl.code(c, n, 0, 0, 0, vs, v, bs, start, size, ws, u, f, o, base, view, run)) : Zo.Inside(_, zs)
  moved(ts, zs, flat, v, start, js, ks, rs, hs, Th.code(c, 0, 0, 0, vs, v, Mz.Sizes(v), Me.St{ws, u}, run, {==}), l, a)

# LEMMA: Touches of a pass, as Within of ./lanes_stay_lane.bend asks
def pass(+n: U32, +x: Me.St, +v: Mm.Buffers, +start: U32, +size: Nat, +ws: Js(), +u: Mm.Buffers, +zs: Zo.Zones(), +flat: Bool, +js: Js(), +ks: Js(), +rs: Js(), +hs: Js(), +f: Yes(Nm.fits(Nu.n32(), size)), +base: Sc.Based(C.St.vs(x), start), +view: Sc.View(v, C.St.bs(x), start, size),
  +run: {Me.Code.run(G.Group.pass(), 0, 0, 0, C.St.vs(x), v) == Some{Me.St{ws, u}} : Maybe<&2, Me.St>}, l: Listed(T.Code.touches(G.Group.pass(), 0, 0, 0, C.St.vs(x), v), flat, js, ks, rs, hs), +a: Allowed(zs, flat, v, start, js, ks, rs, hs)) -> Tt.Touches(n, x, zs):
  code(G.Group.pass(), n, C.St.vs(x), v, C.St.bs(x), start, size, ws, u, zs, flat, js, ks, rs, hs, f, Gt.pass.local(), base, view, run, l, a)
