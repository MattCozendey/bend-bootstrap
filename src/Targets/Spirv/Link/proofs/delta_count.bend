# The labels after a turn
# =======================
#
# At each time the labels count the uses in the slots. So at the end they count those of the new row.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../shared/label.bend as Lb
import ../../../shared/proofs/label_cells.bend as Lc
import ../../Code/impl.bend as Cd
import ../impl.bend as Lk
import ../relocate.bend as Rl
import ./cells_row.bend as R
import ./delta_olds.bend as Do
import ./first_slots.bend as S
import ./fit_order.bend as Fo
import ./mark_list.bend as Ml
import ./marks.bend as Mk
import ./pieces.bend as P
import ./sites.bend as Si
import ./slot_log.bend as Sg

def Fs() -> Data:
  P.Fs()

# The uses of k in n slots from i on
def Rng(n: Nat, +k: Fo.Name(), +l: Sg.Log(), +i: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+m:
      Nat.add(Do.May(Sg.Val(l, i), k), Rng(m, k, l, 1n+i))

def rng.far(n: Nat, +k: Fo.Name(), +l: Sg.Log(), +i: Nat, +j: Nat, +b: Cd.Body, +lt: {Nat.is_lt(j, i) == True{} : Bool}) -> {Rng(n, k, Con{Sg.Ent{j, b}, l}, i) == Rng(n, k, l, i) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++m:
      %Equal.sym(Bool, Nat.is_eq(i, j), False{}, Si.ne.gt(i, j, lt)) : {Nat.add(Do.May(Sg.Val.if(_, b, Sg.Val(l, i)), k), Rng(m, k, Con{Sg.Ent{j, b}, l}, 1n+i)) == Nat.add(Do.May(Sg.Val(l, i), k), Rng(m, k, l, 1n+i)) : Nat}
      Equal.cong(Nat, Nat, x => Nat.add(Do.May(Sg.Val(l, i), k), x), Rng(m, k, Con{Sg.Ent{j, b}, l}, 1n+i), Rng(m, k, l, 1n+i), rng.far(m, k, l, 1n+i, j, b, K.lt.succ(j, i, lt)))

# a set of a slot changes the uses of this slot only
def rng.set(n: Nat, d: Nat, +k: Fo.Name(), +l: Sg.Log(), +i: Nat, +b: Cd.Body, +lt: {Nat.is_lt(d, n) == True{} : Bool}) ->
  {Nat.add(Do.May(Sg.Val(l, Nat.add(d, i)), k), Rng(n, k, Con{Sg.Ent{Nat.add(d, i), b}, l}, i)) == Nat.add(Fo.Uses(k, b), Rng(n, k, l, i)) : Nat}:
  match n d:
    case 0n +e:
      K.lt.zero({Nat.add(Do.May(Sg.Val(l, Nat.add(e, i)), k), 0n) == Nat.add(Fo.Uses(k, b), 0n) : Nat}, e, lt)
    case 1n++m 0n:
      +l1 : Sg.Log() = Con{Sg.Ent{i, b}, l}
      +old = Do.May(Sg.Val(l, i), k)
      +new = Fo.Uses(k, b)
      +rest = Rng(m, k, l, 1n+i)
      %Equal.sym(Bool, Nat.is_eq(i, i), True{}, Ml.eq.self(i)) : {Nat.add(old, Nat.add(Do.May(Sg.Val.if(_, b, Sg.Val(l, i)), k), Rng(m, k, l1, 1n+i))) == Nat.add(new, Nat.add(old, rest)) : Nat}
      %Equal.sym(Nat, Rng(m, k, l1, 1n+i), rest, rng.far(m, k, l, 1n+i, i, b, K.lt.next(i))) : {Nat.add(old, Nat.add(new, _)) == Nat.add(new, Nat.add(old, rest)) : Nat}
      K.add.swap(new, old, rest)
    case 1n++m 1n++e:
      +j = Nat.add(e, 1n+i)
      +l1 : Sg.Log() = Con{Sg.Ent{j, b}, l}
      +here = Do.May(Sg.Val(l, i), k)
      +old = Do.May(Sg.Val(l, j), k)
      +new = Fo.Uses(k, b)
      %K.add.succ(e, i) : {Nat.add(Do.May(Sg.Val(l, _), k), Nat.add(Do.May(Sg.Val(Con{Sg.Ent{_, b}, l}, i), k), Rng(m, k, Con{Sg.Ent{_, b}, l}, 1n+i))) == Nat.add(new, Nat.add(here, Rng(m, k, l, 1n+i))) : Nat}
      %Equal.sym(Bool, Nat.is_eq(i, j), False{}, K.lt.ne(i, j, K.le.lt(i, j, K.le.right(e, 1n+i)))) : {Nat.add(old, Nat.add(Do.May(Sg.Val.if(_, b, Sg.Val(l, i)), k), Rng(m, k, l1, 1n+i))) == Nat.add(new, Nat.add(here, Rng(m, k, l, 1n+i))) : Nat}
      %Equal.sym(Nat, Nat.add(old, Nat.add(here, Rng(m, k, l1, 1n+i))), Nat.add(here, Nat.add(old, Rng(m, k, l1, 1n+i))), K.add.swap(here, old, Rng(m, k, l1, 1n+i))) : {_ == Nat.add(new, Nat.add(here, Rng(m, k, l, 1n+i))) : Nat}
      %Equal.sym(Nat, Nat.add(new, Nat.add(here, Rng(m, k, l, 1n+i))), Nat.add(here, Nat.add(new, Rng(m, k, l, 1n+i))), K.add.swap(here, new, Rng(m, k, l, 1n+i))) : {Nat.add(here, Nat.add(old, Rng(m, k, l1, 1n+i))) == _ : Nat}
      Equal.cong(Nat, Nat, x => Nat.add(here, x), Nat.add(old, Rng(m, k, l1, 1n+i)), Nat.add(new, Rng(m, k, l, 1n+i)), rng.set(m, e, k, l, 1n+i, b, lt))

# a call has no label
def target.uses(m: Maybe<&2, Nat>, +k: Fo.Name()) -> {Fo.Uses.words(k, [Rl.Fragment.target(m)]) == 0n : Nat}:
  match m:
    case None{}:
      {==}
    case Some{_}:
      {==}

def frag.uses(ws: P.Ws(), +names: R.Names(), +k: Fo.Name()) -> {Fo.Uses.words(k, Rl.Fragment.words(ws, names)) == Fo.Uses.words(k, ws) : Nat}:
  match ws:
    case Nil{}:
      {==}
    case Con{Cd.Word32.fn{+f}, Nil{}}:
      target.uses(Nm.Trie.get(Nat, Lk.Fn.key(f), names), k)
    case Con{Cd.Word32.fn{_}, Con{_, _}}:
      {==}
    case Con{Cd.Word32.k{_}, _}:
      {==}
    case Con{Cd.Word32.label{_}, _}:
      {==}
    case Con{Cd.Word32.high{_, _}, _}:
      {==}

def body.uses(x: Rl.Fragment, +names: R.Names(), +k: Fo.Name()) -> {Fo.Uses(k, S.Slot.body(x, names)) == Fo.Uses.words(k, Mk.Fw(x)) : Nat}:
  match x:
    case Rl.Fragment{_, _, _, +ws}:
      frag.uses(ws, names, k)

# the count after one more write
def write.count(+x: Rl.Fragment, +names: R.Names(), +k: Fo.Name(), +l: Sg.Log(), +os: Lc.Ops(), +n: Nat, +lt: {Nat.is_lt(Mk.Idx(x), n) == True{} : Bool}, +e: {Lc.Count(os, k) == Rng(n, k, l, 0n) : Nat}) ->
  {Lc.Count(Do.Drop(Sg.Val(l, Mk.Idx(x)), Fo.Ops.words(Mk.Fw(x), os)), k) == Rng(n, k, Con{Sg.Ent{Mk.Idx(x), S.Slot.body(x, names)}, l}, 0n) : Nat}:
  +j = Mk.Idx(x)
  +b = S.Slot.body(x, names)
  +old = Do.May(Sg.Val(l, j), k)
  +new = Rng(n, k, Con{Sg.Ent{j, b}, l}, 0n)
  +os1 = Fo.Ops.words(Mk.Fw(x), os)
  +set : {Nat.add(old, new) == Nat.add(Fo.Uses(k, b), Rng(n, k, l, 0n)) : Nat} = (%K.add.zero(j) : {Nat.add(Do.May(Sg.Val(l, _), k), Rng(n, k, Con{Sg.Ent{_, b}, l}, 0n)) == Nat.add(Fo.Uses(k, b), Rng(n, k, l, 0n)) : Nat}; rng.set(n, j, k, l, 0n, b, lt))
  %Equal.sym(Nat, Lc.Count(Do.Drop(Sg.Val(l, j), os1), k), Nat.sub(Lc.Count(os1, k), old), Do.count.may(Sg.Val(l, j), os1, k)) : {_ == new : Nat}
  %Equal.sym(Nat, Lc.Count(os1, k), Nat.add(Fo.Uses.words(k, Mk.Fw(x)), Lc.Count(os, k)), Fo.count.words(Mk.Fw(x), os, k)) : {Nat.sub(_, old) == new : Nat}
  %Equal.sym(Nat, Lc.Count(os, k), Rng(n, k, l, 0n), e) : {Nat.sub(Nat.add(Fo.Uses.words(k, Mk.Fw(x)), _), old) == new : Nat}
  %body.uses(x, names, k) : {Nat.sub(Nat.add(_, Rng(n, k, l, 0n)), old) == new : Nat}
  %set : {Nat.sub(_, old) == new : Nat}
  K.sub.add(old, new)

# FACT: and after all old pieces
def olds.count(xs: Fs(), +names: R.Names(), +k: Fo.Name(), +l: Sg.Log(), +os: Lc.Ops(), +n: Nat, +ys: Fs(), h: Ml.Fine(xs, ys, n), +e: {Lc.Count(os, k) == Rng(n, k, l, 0n) : Nat}) -> {Lc.Count(Do.Old.ops(xs, names, l, os), k) == Rng(n, k, Do.Old.log(xs, names, l), 0n) : Nat}:
  match xs h:
    case Nil{} _:
      e
    case Con{+x, +rest} Tuple{Tuple{_, +lt}, more}:
      olds.count(rest, names, k, Con{Sg.Ent{Mk.Idx(x), S.Slot.body(x, names)}, l}, Do.Drop(Sg.Val(l, Mk.Idx(x)), Fo.Ops.words(Mk.Fw(x), os)), n, ys, more, write.count(x, names, k, l, os, n, lt, e))

# The uses in pieces
# ------------------

def Uses(+k: Fo.Name(), ys: Fs()) -> Nat:
  match ys:
    case Nil{}:
      0n
    case Con{y, rest}:
      Nat.add(Fo.Uses.words(k, Mk.Fw(y)), Uses(k, rest))

def says.count(ys: Fs(), +i: Nat, +names: R.Names(), +l: Sg.Log(), +k: Fo.Name(), h: Sg.Says(ys, i, names, l)) -> {Rng(R.Len(ys), k, l, i) == Uses(k, ys) : Nat}:
  match ys h:
    case Nil{} _:
      {==}
    case Con{+y, +rest} Tuple{+e, more}:
      %Equal.sym(Maybe<&2, Cd.Body>, Sg.Val(l, i), Some{S.Slot.body(y, names)}, e) : {Nat.add(Do.May(_, k), Rng(R.Len(rest), k, l, 1n+i)) == Nat.add(Fo.Uses.words(k, Mk.Fw(y)), Uses(k, rest)) : Nat}
      K.cong2(Nat, Nat, Nat, a => b => Nat.add(a, b), Fo.Uses(k, S.Slot.body(y, names)), Fo.Uses.words(k, Mk.Fw(y)), Rng(R.Len(rest), k, l, 1n+i), Uses(k, rest), body.uses(y, names, k), says.count(rest, 1n+i, names, l, k, more))

def uses.app(xs: Fs(), +ys: Fs(), +k: Fo.Name()) -> {Uses(k, K.app(Rl.Fragment, xs, ys)) == Nat.add(Uses(k, xs), Uses(k, ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +u = Fo.Uses.words(k, Mk.Fw(x))
      %Equal.sym(Nat, Nat.add(Nat.add(u, Uses(k, rest)), Uses(k, ys)), Nat.add(u, Nat.add(Uses(k, rest), Uses(k, ys))), K.add.assoc(u, Uses(k, rest), Uses(k, ys))) : {Nat.add(u, Uses(k, K.app(Rl.Fragment, rest, ys))) == _ : Nat}
      Equal.cong(Nat, Nat, n => Nat.add(u, n), Uses(k, K.app(Rl.Fragment, rest, ys)), Nat.add(Uses(k, rest), Uses(k, ys)), uses.app(rest, ys, k))

# the labels of pieces, as operations
def Ops(ys: Fs(), os: Lc.Ops()) -> Lc.Ops():
  match ys:
    case Nil{}:
      os
    case Con{y, rest}:
      Ops(rest, Fo.Ops.words(Mk.Fw(y), os))

def ops.run(ys: Fs(), +os: Lc.Ops()) -> {S.Labels(ys, Lc.Run(os)) == Lc.Run(Ops(ys, os)) : Lb.Labels}:
  match ys:
    case Nil{}:
      {==}
    case Con{Rl.Fragment{_, _, _, +ws}, +rest}:
      %Equal.sym(Lb.Labels, Lk.Labels.words(ws, Lc.Run(os)), Lc.Run(Fo.Ops.words(ws, os)), Fo.words.run(ws, os)) : {S.Labels(rest, _) == Lc.Run(Ops(rest, Fo.Ops.words(ws, os))) : Lb.Labels}
      ops.run(rest, Fo.Ops.words(ws, os))

def ops.count(ys: Fs(), +os: Lc.Ops(), +k: Fo.Name()) -> {Lc.Count(Ops(ys, os), k) == Nat.add(Uses(k, ys), Lc.Count(os, k)) : Nat}:
  match ys:
    case Nil{}:
      {==}
    case Con{+y, +rest}:
      +u = Fo.Uses.words(k, Mk.Fw(y))
      +t = Uses(k, rest)
      +n = Lc.Count(os, k)
      %Equal.sym(Nat, Nat.add(Nat.add(u, t), n), Nat.add(u, Nat.add(t, n)), K.add.assoc(u, t, n)) : {Lc.Count(Ops(rest, Fo.Ops.words(Mk.Fw(y), os)), k) == _ : Nat}
      %K.add.swap(u, t, n) : {Lc.Count(Ops(rest, Fo.Ops.words(Mk.Fw(y), os)), k) == _ : Nat}
      %Fo.count.words(Mk.Fw(y), os, k) : {Lc.Count(Ops(rest, Fo.Ops.words(Mk.Fw(y), os)), k) == Nat.add(t, _) : Nat}
      ops.count(rest, Fo.Ops.words(Mk.Fw(y), os), k)

# Two counts that agree
# ---------------------

def none.count(n: Nat, +a: Lc.Ops(), +b: Lc.Ops(), +k: Fo.Name(), +h: Lc.Half(b, a), +ea: {Lc.Count(a, k) == 0n : Nat}, +e: {Lc.Count(b, k) == n : Nat}) -> {0n == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++m:
      K.trans3(Nat, 0n, Lc.Count(a, k), Lc.Count(b, k), 1n+m, Equal.sym(Nat, Lc.Count(a, k), 0n, ea), Equal.sym(Nat, Lc.Count(b, k), Lc.Count(a, k), Lc.all.at(b, k, m, q => {Lc.Count(b, q) == Lc.Count(a, q) : Nat}, h, e)), e)

def some.count(n: Nat, +a: Lc.Ops(), +b: Lc.Ops(), +k: Fo.Name(), +g: Lc.Agree(a, b), +e: {Lc.Count(a, k) == n : Nat}) -> {Lc.Count(a, k) == Lc.Count(b, k) : Nat}:
  match n:
    case 0n:
      %Equal.sym(Nat, Lc.Count(a, k), 0n, e) : {_ == Lc.Count(b, k) : Nat}
      none.count(Lc.Count(b, k), a, b, k, K.p2.snd(Lc.Half(a, b), Lc.Half(b, a), g), e, {==})
    case 1n++m:
      Lc.all.at(a, k, m, q => {Lc.Count(a, q) == Lc.Count(b, q) : Nat}, K.p2.fst(Lc.Half(a, b), Lc.Half(b, a), g), e)

# FACT: then they count the same for each label
def agree.count(+a: Lc.Ops(), +b: Lc.Ops(), +k: Fo.Name(), +g: Lc.Agree(a, b)) -> {Lc.Count(a, k) == Lc.Count(b, k) : Nat}:
  some.count(Lc.Count(a, k), a, b, k, g, {==})
