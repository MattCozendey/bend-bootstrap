# The slots of the first link
# ===========================
#
# Each piece becomes the function of a slot, whose name is its index. From an empty program the
# pieces of a row give the places, the labels and the slots of that row, in its order.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Names/proof.bend as Np
import ../../../shared/label.bend as Lb
import ../../../shared/place.bend as Pl
import ../../Build/impl.bend as C
import ../../Code/impl.bend as Cd
import ../edit.bend as Ed
import ../impl.bend as Lk
import ../relocate.bend as Rl
import ./edit.bend as J
import ./trail.bend as Tr
import ./pieces.bend as P
import ./cells_row.bend as R

def Name() -> Data:
  List<&2, Word(8n)>

# The names of the slots differ
# -----------------------------

def Key(i: Nat) -> Name():
  Lk.Fn.key(Rl.Fragment.fn(i))

# the number that four bytes make
def Back(bs: Name()) -> U32:
  match bs:
    case Con{a, Con{b, Con{c, Con{d, Nil{}}}}}:
      U32{W.cat(16n, 16n, W.cat(8n, 8n, a, b), W.cat(8n, 8n, c, d))}
    case _:
      0

def back.bytes(x: U32) -> {Back(C.U32.bytes(x, Nil{})) == x : U32}:
  match x:
    case U32{+w}:
      +l = Sd.Word.low(16n, 16n, w)
      +h = Sd.Word.high(16n, 16n, w)
      %Equal.sym(Word(16n), W.cat(8n, 8n, Sd.Word.low(8n, 8n, l), Sd.Word.high(8n, 8n, l)), l, W.cat.eta(8n, 8n, l)) :
        {U32{W.cat(16n, 16n, _, W.cat(8n, 8n, Sd.Word.low(8n, 8n, h), Sd.Word.high(8n, 8n, h)))} == U32{w} : U32}
      %Equal.sym(Word(16n), W.cat(8n, 8n, Sd.Word.low(8n, 8n, h), Sd.Word.high(8n, 8n, h)), h, W.cat.eta(8n, 8n, h)) : {U32{W.cat(16n, 16n, l, _)} == U32{w} : U32}
      Equal.cong(Word(32n), U32, v => U32{v}, W.cat(16n, 16n, l, h), w, W.cat.eta(16n, 16n, w))

# the index that a name has
def Unkey(k: Name()) -> U32:
  match k:
    case Con{_, Con{_, Con{_, Con{_, bs}}}}:
      Back(bs)
    case _:
      0

def unkey.key(+i: Nat) -> {Unkey(Key(i)) == U32.from_nat(i) : U32}:
  back.bytes(U32.from_nat(i))

def key.ne.if(b: Bool, +i: Nat, +j: Nat, +e: {Sd.Name.is_eq(Key(i), Key(j)) == b : Bool}, ne: {U32.is_eq(U32.from_nat(i), U32.from_nat(j)) == False{} : Bool}) ->
  {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      +same = K.trans3(U32, U32.from_nat(i), Unkey(Key(i)), Unkey(Key(j)), U32.from_nat(j), Equal.sym(U32, Unkey(Key(i)), U32.from_nat(i), unkey.key(i)),
        Equal.cong(Name(), U32, k => Unkey(k), Key(i), Key(j), Np.name.eq(Key(i), Key(j), e)), unkey.key(j))
      K.sym_trans(Bool, U32.is_eq(U32.from_nat(i), U32.from_nat(j)), True{}, False{},
        (%same : {U32.is_eq(U32.from_nat(i), _) == True{} : Bool}; Np.u32.refl(U32.from_nat(i))), ne)

def key.ne(+i: Nat, +j: Nat, +n: Nat, +small: P.Small(n), +lt: {Nat.is_lt(i, j) == True{} : Bool}, +le: {Nat.is_le(j, n) == True{} : Bool}) -> {Sd.Name.is_eq(Key(j), Key(i)) == False{} : Bool}:
  key.ne.if(Sd.Name.is_eq(Key(j), Key(i)), j, i, {==},
    Q.eq.sym(U32.from_nat(i), U32.from_nat(j), False{},
      J.nat.ne.u32(i, j, N.fits.le(Nu.n32(), i, n, K.le.trans(i, j, n, K.lt.weak(i, j, lt), le), small), N.fits.le(Nu.n32(), j, n, le, small), K.lt.ne(i, j, lt))))

def index.ne(+i: Nat, +j: Nat, +n: Nat, +small: P.Small(n), +lt: {Nat.is_lt(i, j) == True{} : Bool}, +le: {Nat.is_le(j, n) == True{} : Bool}) ->
  {U32.is_eq(U32.from_nat(i), U32.from_nat(j)) == False{} : Bool}:
  J.nat.ne.u32(i, j, N.fits.le(Nu.n32(), i, n, K.le.trans(i, j, n, K.lt.weak(i, j, lt), le), small), N.fits.le(Nu.n32(), j, n, le, small), K.lt.ne(i, j, lt))

# What the pieces give
# --------------------

def Slot.body(x: Rl.Fragment, names: R.Names()) -> Cd.Body:
  match x:
    case Rl.Fragment{i, _, k, ws}:
      Cd.Body.of(Rl.Fragment.fn(i), k, Rl.Fragment.words(ws, names))

def Slots.of(xs: P.Fs(), +names: R.Names()) -> List<&2, Cd.Body>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{x, rest}:
      Con{Slot.body(x, names), Slots.of(rest, names)}

def Parts(xs: P.Fs()) -> List<&2, Pl.Part>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{Rl.Fragment{i, w, _, _}, rest}:
      Con{Pl.Part{Key(i), U32.from_nat(w)}, Parts(rest)}

def Labels(xs: P.Fs(), ls: Lb.Labels) -> Lb.Labels:
  match xs:
    case Nil{}:
      ls
    case Con{Rl.Fragment{_, _, _, ws}, rest}:
      Labels(rest, Lk.Labels.words(ws, ls))

def Tree(xs: P.Fs(), +i: Nat, +names: R.Names(), bs: Ed.Bodies.Tree()) -> Ed.Bodies.Tree():
  match xs:
    case Nil{}:
      bs
    case Con{x, rest}:
      Tree(rest, 1n+i, names, Ed.Bodies.set(bs, i, Some{Slot.body(x, names)}))

def Dirty(xs: P.Fs(), +i: Nat, js: List<&2, Nat>) -> List<&2, Nat>:
  match xs:
    case Nil{}:
      js
    case Con{_, rest}:
      Dirty(rest, 1n+i, Con{i, js})

# no name of the slots from i on is in the places
def Absent(xs: P.Fs(), +i: Nat, +ps: Pl.Places) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{_, rest}:
      K.P2({Pl.Places.slot(ps, Key(i)) == None{} : Maybe<&2, Nat>}, Absent(rest, 1n+i, ps))

def absent.none(xs: P.Fs(), +i: Nat) -> Absent(xs, i, Pl.Places.none()):
  match xs:
    case Nil{}:
      Unit{}
    case Con{_, +rest}:
      ({==}, absent.none(rest, 1n+i))

def slot.other(ps: Pl.Places, +j: Name(), +k: Name(), +w: U32, ne: {Sd.Name.is_eq(j, k) == False{} : Bool}) ->
  {Pl.Places.slot(Pl.Places.add(ps, k, w), j) == Pl.Places.slot(ps, j) : Maybe<&2, Nat>}:
  match ps:
    case Pl.Places{+ks, +t}:
      Np.get.other(Nat, j, k, Some{Pl.Sums.count(t)}, ks, ne)

def absent.add(xs: P.Fs(), +i: Nat, +j: Nat, +w: U32, +n: Nat, +small: P.Small(n), +ps: Pl.Places, f: P.Fit(xs, j, n), +lt: {Nat.is_lt(i, j) == True{} : Bool}, a: Absent(xs, j, ps)) ->
  Absent(xs, j, Pl.Places.add(ps, Key(i), w)):
  match xs f a:
    case Nil{} _ _:
      Unit{}
    case Con{Rl.Fragment{_, _, _, _}, +rest} Tuple{_, +more} Tuple{+e, +others}:
      +le = K.lt.weak(j, n, K.le.lt(j, n, P.fit.le(rest, 1n+j, n, more)))
      (Equal.trans(Maybe<&2, Nat>, Pl.Places.slot(Pl.Places.add(ps, Key(i), w), Key(j)), Pl.Places.slot(ps, Key(j)), None{},
        slot.other(ps, Key(j), Key(i), w, key.ne(i, j, n, small, lt, le)), e),
        absent.add(rest, i, 1n+j, w, n, small, ps, more, K.lt.succ(i, j, lt), others))

# all pieces, from the slot i on
def puts.are(xs: P.Fs(), +i: Nat, +names: R.Names(), +ps: Pl.Places, +ls: Lb.Labels, +bs: Ed.Bodies.Tree(), +packed: Bool, +js: List<&2, Nat>, +n: Nat, +small: P.Small(n),
  f: P.Fit(xs, i, n), +idx: Tr.Indexed(ps), +ec: {Ed.Places.count(ps) == i : Nat}, a: Absent(xs, i, ps)) ->
  {Ed.Delta.put.bodies(xs, names, Ed.Delta{ps, ls, bs, packed, js}) ==
    Ed.Delta{Pl.Places.adds(Parts(xs), ps), Labels(xs, ls), Tree(xs, i, names, bs), packed, Dirty(xs, i, js)} : Ed.Delta}:
  match xs f a:
    case Nil{} _ _:
      {==}
    case Con{Rl.Fragment{+j, +w, +top, +ws}, +rest} Tuple{+q, +more} Tuple{+e, +others}:
      +b = Cd.Body.of(Rl.Fragment.fn(i), top, Rl.Fragment.words(ws, names))
      +part = U32.from_nat(w)
      +ls1 = Lk.Labels.words(ws, ls)
      +ps1 = Pl.Places.add(ps, Key(i), part)
      +end : Ed.Delta = Ed.Delta{Pl.Places.adds(Parts(rest), ps1), Labels(rest, ls1), Tree(rest, 1n+i, names, Ed.Bodies.set(bs, i, Some{b})), packed, Dirty(rest, 1n+i, Con{i, js})}
      %Equal.sym(Nat, j, i, q) : {Ed.Delta.put.bodies(Con{Rl.Fragment{_, w, top, ws}, rest}, names, Ed.Delta{ps, ls, bs, packed, js}) ==
        Ed.Delta{Pl.Places.adds(Parts(Con{Rl.Fragment{_, w, top, ws}, rest}), ps), Labels(rest, ls1), Tree(Con{Rl.Fragment{_, w, top, ws}, rest}, i, names, bs), packed, Dirty(rest, 1n+i, Con{i, js})} : Ed.Delta}
      %Equal.sym(Maybe<&2, Nat>, Pl.Places.slot(ps, Key(i)), None{}, e) :
        {Ed.Delta.put.bodies(rest, names, Ed.Delta.put.at(_, Key(i), b, part, Ed.Delta{ps, ls1, bs, packed, js})) == end : Ed.Delta}
      %Equal.sym(Nat, Ed.Places.count(ps), i, ec) : {Ed.Delta.put.bodies(rest, names, Ed.Delta{ps1, ls1, Ed.Bodies.set(bs, _, Some{b}), packed, Con{_, js}}) == end : Ed.Delta}
      puts.are(rest, 1n+i, names, ps1, ls1, Ed.Bodies.set(bs, i, Some{b}), packed, Con{i, js}, n, small, more, Tr.indexed.add(ps, Key(i), part, idx),
        Equal.trans(Nat, Ed.Places.count(ps1), 1n+Ed.Places.count(ps), 1n+i, Tr.count.add(ps, Key(i), part, idx), Equal.cong(Nat, Nat, x => 1n+x, Ed.Places.count(ps), i, ec)),
        absent.add(rest, i, 1n+i, part, n, small, ps, more, K.lt.next(i), others))

# The slots in their order
# ------------------------

def tree.other(xs: P.Fs(), +i: Nat, +k: Nat, +names: R.Names(), +bs: Ed.Bodies.Tree(), +n: Nat, +small: P.Small(n), f: P.Fit(xs, i, n), +lt: {Nat.is_lt(k, i) == True{} : Bool}) ->
  {Ed.Bodies.get(Tree(xs, i, names, bs), k) == Ed.Bodies.get(bs, k) : Maybe<&2, Cd.Body>}:
  match xs f:
    case Nil{} _:
      {==}
    case Con{Rl.Fragment{+j, +w, +top, +ws}, +rest} Tuple{_, +more}:
      +b : Maybe<&2, Cd.Body> = Some{Slot.body(Rl.Fragment{j, w, top, ws}, names)}
      +bs1 = Ed.Bodies.set(bs, i, b)
      +le = K.lt.weak(i, n, K.le.lt(i, n, P.fit.le(rest, 1n+i, n, more)))
      Equal.trans(Maybe<&2, Cd.Body>, Ed.Bodies.get(Tree(rest, 1n+i, names, bs1), k), Ed.Bodies.get(bs1, k), Ed.Bodies.get(bs, k),
        tree.other(rest, 1n+i, k, names, bs1, n, small, more, K.lt.succ(k, i, lt)),
        J.bodies.get.other(bs, k, i, b, J.nat.ne.u32(k, i, N.fits.le(Nu.n32(), k, n, K.le.trans(k, i, n, K.lt.weak(k, i, lt), le), small), N.fits.le(Nu.n32(), i, n, le, small), K.lt.ne(k, i, lt))))

def tree.slots(xs: P.Fs(), +i: Nat, +names: R.Names(), +bs: Ed.Bodies.Tree(), +n: Nat, +small: P.Small(n), f: P.Fit(xs, i, n)) ->
  {J.Slots.bodies(R.Len(xs), i, Tree(xs, i, names, bs)) == Slots.of(xs, names) : List<&2, Cd.Body>}:
  match xs f:
    case Nil{} _:
      {==}
    case Con{Rl.Fragment{+j, +w, +top, +ws}, +rest} Tuple{_, +more}:
      +b = Slot.body(Rl.Fragment{j, w, top, ws}, names)
      +bs1 = Ed.Bodies.set(bs, i, Some{b})
      +t = Tree(rest, 1n+i, names, bs1)
      %Equal.sym(Maybe<&2, Cd.Body>, Ed.Bodies.get(t, i), Some{b}, Equal.trans(Maybe<&2, Cd.Body>, Ed.Bodies.get(t, i), Ed.Bodies.get(bs1, i), Some{b},
        tree.other(rest, 1n+i, i, names, bs1, n, small, more, K.lt.next(i)), J.bodies.get.set(bs, i, Some{b}))) :
        {J.ConsMay(_, J.Slots.bodies(R.Len(rest), 1n+i, t)) == Con{b, Slots.of(rest, names)} : List<&2, Cd.Body>}
      Equal.cong(List<&2, Cd.Body>, List<&2, Cd.Body>, l => Con{b, l}, J.Slots.bodies(R.Len(rest), 1n+i, t), Slots.of(rest, names), tree.slots(rest, 1n+i, names, bs1, n, small, more))
