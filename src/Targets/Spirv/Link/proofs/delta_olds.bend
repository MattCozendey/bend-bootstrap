# The old pieces that a turn writes
# =================================
#
# Each of them has its slot. So the places stay, the slots get one more set each, and the labels lose those of the piece that
# was there.

import Base
import ../../../../Shared/bittree.bend as Bt
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../shared/label.bend as Lb
import ../../../shared/place.bend as Pl
import ../../../shared/proofs/label_cells.bend as Lc
import ../../Code/impl.bend as Cd
import ../edit.bend as Ed
import ../impl.bend as Lk
import ../relocate.bend as Rl
import ./cells_row.bend as R
import ./edit.bend as J
import ./first_slots.bend as S
import ./fit_lack.bend as Fk
import ./fit_order.bend as Fo
import ./mark_list.bend as Ml
import ./marks.bend as Mk
import ./pieces.bend as P
import ./slot_log.bend as Sg
import ./trail.bend as Tr

def Fs() -> Data:
  P.Fs()

def None() -> Ed.Bodies.Tree():
  Bt.MonTree.none{}

# What a slot has
# ---------------

def get.if(c: Bool, +k: Nat, +i: Nat, +b: Cd.Body, +t: Ed.Bodies.Tree(), +m: Maybe<&2, Cd.Body>, +sk: P.Small(k), +si: P.Small(i), +e: {Nat.is_eq(k, i) == c : Bool}, ih: {Ed.Bodies.get(t, k) == m : Maybe<&2, Cd.Body>}) ->
  {Ed.Bodies.get(Ed.Bodies.set(t, i, Some{b}), k) == Sg.Val.if(c, b, m) : Maybe<&2, Cd.Body>}:
  match c:
    case True{}:
      %Equal.sym(Nat, k, i, K.eq.nat(k, i, e)) : {Ed.Bodies.get(Ed.Bodies.set(t, i, Some{b}), _) == Some{b} : Maybe<&2, Cd.Body>}
      J.bodies.get.set(t, i, Some{b})
    case False{}:
      Equal.trans(Maybe<&2, Cd.Body>, Ed.Bodies.get(Ed.Bodies.set(t, i, Some{b}), k), Ed.Bodies.get(t, k), m, J.bodies.get.other(t, k, i, Some{b}, J.nat.ne.u32(k, i, sk, si, e)), ih)

def none.get(k: U32) -> {Ed.Bodies.get.u32(None(), k) == None{} : Maybe<&2, Cd.Body>}:
  J.bodies.get.none.u32(k)

def sets.get(l: Sg.Log(), +k: Nat, +n: Nat, +small: P.Small(n), +sk: P.Small(k), u: Sg.Under(l, n)) -> {Ed.Bodies.get(Sg.Sets(l, None()), k) == Sg.Val(l, k) : Maybe<&2, Cd.Body>}:
  match l u:
    case Nil{} _:
      none.get(U32.from_nat(k))
    case Con{Sg.Ent{+i, +b}, +rest} Tuple{+li, +more}:
      get.if(Nat.is_eq(k, i), k, i, b, Sg.Sets(rest, None()), Sg.Val(rest, k), sk, Sg.fits.lt(i, n, small, li), {==}, sets.get(rest, k, n, small, sk, more))

# Labels that go
# --------------

def Drop.words(ws: P.Ws(), os: Lc.Ops()) -> Lc.Ops():
  match ws:
    case Nil{}:
      os
    case Con{Cd.Word32.label{k}, rest}:
      Drop.words(rest, Con{Lc.Op.less{k}, os})
    case Con{Cd.Word32.high{k, _}, rest}:
      Drop.words(rest, Con{Lc.Op.less{k}, os})
    case Con{_, rest}:
      Drop.words(rest, os)

def Drop(m: Maybe<&2, Cd.Body>, os: Lc.Ops()) -> Lc.Ops():
  match m:
    case None{}:
      os
    case Some{Cd.Body{_, _, _, ws}}:
      Drop.words(ws, os)

def drop.run(ws: P.Ws(), +os: Lc.Ops()) -> {Ed.Labels.words.less(ws, Lc.Run(os)) == Lc.Run(Drop.words(ws, os)) : Lb.Labels}:
  match ws:
    case Nil{}:
      {==}
    case Con{Cd.Word32.label{+k}, +rest}:
      drop.run(rest, Con{Lc.Op.less{k}, os})
    case Con{Cd.Word32.high{+k, _}, +rest}:
      drop.run(rest, Con{Lc.Op.less{k}, os})
    case Con{Cd.Word32.k{_}, +rest}:
      drop.run(rest, os)
    case Con{Cd.Word32.fn{_}, +rest}:
      drop.run(rest, os)

def body.run(m: Maybe<&2, Cd.Body>, +os: Lc.Ops()) -> {Ed.Labels.drop(m, Lc.Run(os)) == Lc.Run(Drop(m, os)) : Lb.Labels}:
  match m:
    case None{}:
      {==}
    case Some{Cd.Body{_, _, _, +ws}}:
      drop.run(ws, os)

def less.one(+k: Fo.Name(), +j: Fo.Name(), +rest: P.Ws(), +os: Lc.Ops(), ih: {Lc.Count(Drop.words(rest, Con{Lc.Op.less{j}, os}), k) == Nat.sub(Lc.Count(Con{Lc.Op.less{j}, os}, k), Fo.Uses.words(k, rest)) : Nat}) ->
  {Lc.Count(Drop.words(rest, Con{Lc.Op.less{j}, os}), k) == Nat.sub(Lc.Count(os, k), Nat.add(Lc.Pick(Lb.Name.cmp(k, j), 1n, 0n), Fo.Uses.words(k, rest))) : Nat}:
  +p = Lc.Pick(Lb.Name.cmp(k, j), 1n, 0n)
  +n = Lc.Count(os, k)
  %Lc.sub.two(n, p, Fo.Uses.words(k, rest)) : {Lc.Count(Drop.words(rest, Con{Lc.Op.less{j}, os}), k) == _ : Nat}
  %Lc.pick.less(Lb.Name.cmp(k, j), n) : {Lc.Count(Drop.words(rest, Con{Lc.Op.less{j}, os}), k) == Nat.sub(_, Fo.Uses.words(k, rest)) : Nat}
  ih

def count.drop(ws: P.Ws(), +os: Lc.Ops(), +k: Fo.Name()) -> {Lc.Count(Drop.words(ws, os), k) == Nat.sub(Lc.Count(os, k), Fo.Uses.words(k, ws)) : Nat}:
  match ws:
    case Nil{}:
      Equal.sym(Nat, Nat.sub(Lc.Count(os, k), 0n), Lc.Count(os, k), K.sub.zero(Lc.Count(os, k)))
    case Con{Cd.Word32.label{+j}, +rest}:
      less.one(k, j, rest, os, count.drop(rest, Con{Lc.Op.less{j}, os}, k))
    case Con{Cd.Word32.high{+j, _}, +rest}:
      less.one(k, j, rest, os, count.drop(rest, Con{Lc.Op.less{j}, os}, k))
    case Con{Cd.Word32.k{_}, +rest}:
      count.drop(rest, os, k)
    case Con{Cd.Word32.fn{_}, +rest}:
      count.drop(rest, os, k)

def May(m: Maybe<&2, Cd.Body>, +k: Fo.Name()) -> Nat:
  match m:
    case None{}:
      0n
    case Some{b}:
      Fo.Uses(k, b)

def count.may(m: Maybe<&2, Cd.Body>, +os: Lc.Ops(), +k: Fo.Name()) -> {Lc.Count(Drop(m, os), k) == Nat.sub(Lc.Count(os, k), May(m, k)) : Nat}:
  match m:
    case None{}:
      Equal.sym(Nat, Nat.sub(Lc.Count(os, k), 0n), Lc.Count(os, k), K.sub.zero(Lc.Count(os, k)))
    case Some{Cd.Body{_, _, _, +ws}}:
      count.drop(ws, os, k)

# The writes
# ----------

def Old.log(xs: Fs(), +names: R.Names(), l: Sg.Log()) -> Sg.Log():
  match xs:
    case Nil{}:
      l
    case Con{+x, rest}:
      Old.log(rest, names, Con{Sg.Ent{Mk.Idx(x), S.Slot.body(x, names)}, l})

def Old.ops(xs: Fs(), +names: R.Names(), +l: Sg.Log(), os: Lc.Ops()) -> Lc.Ops():
  match xs:
    case Nil{}:
      os
    case Con{+x, rest}:
      Old.ops(rest, names, Con{Sg.Ent{Mk.Idx(x), S.Slot.body(x, names)}, l}, Drop(Sg.Val(l, Mk.Idx(x)), Fo.Ops.words(Mk.Fw(x), os)))

def Old.dirty(xs: Fs(), js: List<&2, Nat>) -> List<&2, Nat>:
  match xs:
    case Nil{}:
      js
    case Con{x, rest}:
      Old.dirty(rest, Con{Mk.Idx(x), js})

# each piece has its slot
def Placed(xs: Fs(), +ps: Pl.Places, +n: Nat) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{+x, rest}:
      K.P2(K.P2({Pl.Places.slot(ps, S.Key(Mk.Idx(x))) == Some{Mk.Idx(x)} : Maybe<&2, Nat>}, {Nat.is_lt(Mk.Idx(x), n) == True{} : Bool}), Placed(rest, ps, n))

# FACT: after the old pieces, the places are as before
def olds.are(xs: Fs(), +names: R.Names(), +ps: Pl.Places, +l: Sg.Log(), +os: Lc.Ops(), +packed: Bool, +js: List<&2, Nat>, +n: Nat, +small: P.Small(n), +u: Sg.Under(l, n), h: Placed(xs, ps, n)) ->
  {Ed.Delta.put.bodies(xs, names, Ed.Delta{ps, Lc.Run(os), Sg.Sets(l, None()), packed, js}) ==
    Ed.Delta{ps, Lc.Run(Old.ops(xs, names, l, os)), Sg.Sets(Old.log(xs, names, l), None()), packed, Old.dirty(xs, js)} : Ed.Delta}:
  match xs h:
    case Nil{} _:
      {==}
    case Con{Rl.Fragment{+j, +w, +top, +ws}, +rest} Tuple{Tuple{+e, +lt}, +more}:
      +b = Cd.Body.of(Rl.Fragment.fn(j), top, Rl.Fragment.words(ws, names))
      +l1 : Sg.Log() = Con{Sg.Ent{j, b}, l}
      +t = Sg.Sets(l, None())
      +os1 = Fo.Ops.words(ws, os)
      +os2 = Drop(Sg.Val(l, j), os1)
      +end : Ed.Delta = Ed.Delta{ps, Lc.Run(Old.ops(rest, names, l1, os2)), Sg.Sets(Old.log(rest, names, l1), None()), packed, Old.dirty(rest, Con{j, js})}
      %Equal.sym(Maybe<&2, Nat>, Pl.Places.slot(ps, S.Key(j)), Some{j}, e) :
        {Ed.Delta.put.bodies(rest, names, Ed.Delta.put.at(_, S.Key(j), b, U32.from_nat(w), Ed.Delta{ps, Lk.Labels.words(ws, Lc.Run(os)), t, packed, js})) == end : Ed.Delta}
      %Equal.sym(Lb.Labels, Lk.Labels.words(ws, Lc.Run(os)), Lc.Run(os1), Fo.words.run(ws, os)) :
        {Ed.Delta.put.bodies(rest, names, Ed.Delta{ps, Ed.Labels.drop(Ed.Bodies.get(t, j), _), Ed.Bodies.set(t, j, Some{b}), packed, Con{j, js}}) == end : Ed.Delta}
      %Equal.sym(Maybe<&2, Cd.Body>, Ed.Bodies.get(t, j), Sg.Val(l, j), sets.get(l, j, n, small, Sg.fits.lt(j, n, small, lt), u)) :
        {Ed.Delta.put.bodies(rest, names, Ed.Delta{ps, Ed.Labels.drop(_, Lc.Run(os1)), Ed.Bodies.set(t, j, Some{b}), packed, Con{j, js}}) == end : Ed.Delta}
      %Equal.sym(Lb.Labels, Ed.Labels.drop(Sg.Val(l, j), Lc.Run(os1)), Lc.Run(os2), body.run(Sg.Val(l, j), os1)) :
        {Ed.Delta.put.bodies(rest, names, Ed.Delta{ps, _, Ed.Bodies.set(t, j, Some{b}), packed, Con{j, js}}) == end : Ed.Delta}
      olds.are(rest, names, ps, l1, os2, packed, Con{j, js}, n, small, (lt, u), more)

# The slots after them
# --------------------

def under.olds(xs: Fs(), +names: R.Names(), +l: Sg.Log(), +n: Nat, +u: Sg.Under(l, n), +ys: Fs(), h: Ml.Fine(xs, ys, n)) -> Sg.Under(Old.log(xs, names, l), n):
  match xs h:
    case Nil{} _:
      u
    case Con{+x, +rest} Tuple{Tuple{_, +lt}, more}:
      under.olds(rest, names, Con{Sg.Ent{Mk.Idx(x), S.Slot.body(x, names)}, l}, n, (lt, u), ys, more)

# the index i is written, or the log l has the piece y there
def Base(hit: Bool, +l: Sg.Log(), +i: Nat, +y: Rl.Fragment, +names: R.Names()) -> Data:
  match hit:
    case True{}:
      Unit
    case False{}:
      {Sg.Val(l, i) == Some{S.Slot.body(y, names)} : Maybe<&2, Cd.Body>}

def base.next(c: Bool, more: Bool, +l: Sg.Log(), +i: Nat, +x: Rl.Fragment, +y: Rl.Fragment, +names: R.Names(), +ys: Fs(), +e: {Nat.is_eq(i, Mk.Idx(x)) == c : Bool}, +fx: {Mk.Find(ys, Mk.Idx(x)) == Some{x} : Maybe<&2, Rl.Fragment>},
  +fy: {Mk.Find(ys, i) == Some{y} : Maybe<&2, Rl.Fragment>}, h: Base(Bool.or(c, more), l, i, y, names)) -> Base(more, Con{Sg.Ent{Mk.Idx(x), S.Slot.body(x, names)}, l}, i, y, names):
  match c more:
    case True{} True{}:
      Unit{}
    case False{} True{}:
      Unit{}
    case True{} False{}:
      +same : {Some{x} == Some{y} : Maybe<&2, Rl.Fragment>} = Equal.trans(Maybe<&2, Rl.Fragment>, Some{x}, Mk.Find(ys, Mk.Idx(x)), Some{y}, Equal.sym(Maybe<&2, Rl.Fragment>, Mk.Find(ys, Mk.Idx(x)), Some{x}, fx), (%K.eq.nat(i, Mk.Idx(x), e) : {Mk.Find(ys, _) == Some{y} : Maybe<&2, Rl.Fragment>}; fy))
      %Equal.sym(Bool, Nat.is_eq(i, Mk.Idx(x)), True{}, e) : {Sg.Val.if(_, S.Slot.body(x, names), Sg.Val(l, i)) == Some{S.Slot.body(y, names)} : Maybe<&2, Cd.Body>}
      Equal.cong(Rl.Fragment, Maybe<&2, Cd.Body>, z => Some{S.Slot.body(z, names)}, x, y, K.some.inj(Rl.Fragment, x, y, same))
    case False{} False{}:
      %Equal.sym(Bool, Nat.is_eq(i, Mk.Idx(x)), False{}, e) : {Sg.Val.if(_, S.Slot.body(x, names), Sg.Val(l, i)) == Some{S.Slot.body(y, names)} : Maybe<&2, Cd.Body>}
      h

# FACT: then the slot i has the piece y
def olds.val(xs: Fs(), +names: R.Names(), +l: Sg.Log(), +i: Nat, +y: Rl.Fragment, +n: Nat, +ys: Fs(), h: Ml.Fine(xs, ys, n), +fy: {Mk.Find(ys, i) == Some{y} : Maybe<&2, Rl.Fragment>}, b: Base(Ml.Hit(xs, i), l, i, y, names)) ->
  {Sg.Val(Old.log(xs, names, l), i) == Some{S.Slot.body(y, names)} : Maybe<&2, Cd.Body>}:
  match xs h:
    case Nil{} _:
      b
    case Con{+x, +rest} Tuple{Tuple{+fx, _}, more}:
      olds.val(rest, names, Con{Sg.Ent{Mk.Idx(x), S.Slot.body(x, names)}, l}, i, y, n, ys, more, fy, base.next(Nat.is_eq(i, Mk.Idx(x)), Ml.Hit(rest, i), l, i, x, y, names, ys, {==}, fx, fy, b))
