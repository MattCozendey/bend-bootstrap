# Clean slots retain their linked words
# =====================================
#
# An old program has no dangling calls. In a consistent label table a name in
# use is either first in its hash cell or on the collision list. These are local
# conditions on one program, independent of which slots an edit will touch.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/bittree.bend as Bt
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/bools.bend as Bls
import ../../../../Shared/proofs/num.bend as N
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../shared/place.bend as Pl
import ../../../shared/label.bend as Lb
import ../../../shared/proofs/label_cells.bend as La
import ../../../shared/proofs/label_laws.bend as Ll
import ../../Code/impl.bend as Cd
import ../impl.bend as Lk
import ../edit.bend as Ed
import ../host.bend as H
import ./edit.bend as J
import ./trail.bend as Tr
import ../../../../Shared/proofs/nums.bend as Nu

def Listed(+l: Lb.Labels, +k: La.Name()) -> Data:
  {Ll.Is(l, k) == Bool.not(La.Mem(Lb.Labels.others(l), k)) : Bool}

def Labelled(w: Cd.Word32, l: Lb.Labels) -> Data:
  match w:
    case Cd.Word32.label{k}: Listed(l, k)
    case Cd.Word32.high{k, _}: Listed(l, k)
    case _: Unit

def Labels(ws: List<&2, Cd.Word32>, +l: Lb.Labels) -> Data:
  match ws:
    case Nil{}: Unit
    case Con{w, rest}: K.P2(Labelled(w, l), Labels(rest, l))

def Uses(b: Maybe<&2, Cd.Body>, l: Lb.Labels) -> Data:
  match b:
    case None{}: Unit
    case Some{Cd.Body{_, _, _, ws}}: Labels(ws, l)

def Accounted(n: Nat, +i: Nat, +t: Ed.Bodies.Tree(), +l: Lb.Labels) -> Data:
  match n:
    case 0n: Unit
    case 1n+m: K.P2(Uses(Ed.Bodies.get(t, i), l), Accounted(m, 1n+i, t, l))

def Resolved(n: Nat, +i: Nat, +t: Ed.Bodies.Tree(), +p: Pl.Places) -> Data:
  match n:
    case 0n: Unit
    case 1n+m: K.P2({Ed.Body.lack(Ed.Bodies.get(t, i), t, p) == False{} : Bool}, Resolved(m, 1n+i, t, p))

# Only the collision list can change the number of a label still in use.
def label.number(+k: La.Name(), +l: Lb.Labels, +r: Lb.Labels,
  +eq: {Lb.Labels.others(l) == Lb.Labels.others(r) : La.Names()}, a: Listed(l, k), b: Listed(r, k)) ->
  {Lb.Label.number(Nm.Name.hash(k), k, l) == Lb.Label.number(Nm.Name.hash(k), k, r) : U32}:
  +c = La.Cell(k)
  +same = Equal.trans(Bool, Ll.Is(l, k), Bool.not(La.Mem(Lb.Labels.others(r), k)), Ll.Is(r, k),
    (%eq : {Ll.Is(l, k) == Bool.not(La.Mem(_, k)) : Bool}; a), Equal.sym(Bool, Ll.Is(r, k), Bool.not(La.Mem(Lb.Labels.others(r), k)), b))
  %same : {Lb.Label.number(Nm.Name.hash(k), k, l) == Lb.Label.index.if(_, U32.or(4194304, c), u => Lb.Label.index(Lb.Labels.others(r), k, 0)) : U32}
  %eq : {Lb.Label.number(Nm.Name.hash(k), k, l) == Lb.Label.index.if(Ll.Is(l, k), U32.or(4194304, c), u => Lb.Label.index(_, k, 0)) : U32}
  {==}

def label.same(+k: La.Name(), +l: Lb.Labels, +r: Lb.Labels,
  +eq: {Lb.Labels.others(l) == Lb.Labels.others(r) : La.Names()}, a: Listed(l, k), b: Listed(r, k)) ->
  {Lk.Label.of(k, l) == Lk.Label.of(k, r) : U32}:
  Equal.cong(U32, U32, x => Lk.Label.of.if(Sd.Name.is_eq(k, Nt.Name.bool(False{})), 64, u => Lk.Label.of.if(Sd.Name.is_eq(k, Nt.Name.bool(True{})), 65, v => x)),
    Lb.Label.number(Nm.Name.hash(k), k, l), Lb.Label.number(Nm.Name.hash(k), k, r), label.number(k, l, r, eq, a, b))

def call.same(+k: La.Name(), +p: Pl.Places, +t: Ed.Bodies.Tree(), +q: Pl.Places, +u: Ed.Bodies.Tree(), +js: List<&2, Nat>,
  h: Tr.Trail<Tr.Slots{p, t, Nil{}}, Tr.Slots{q, u, js}>, i: Maybe<&2, Nat>,
  e: {Ed.Places.slot(p, k) == i : Maybe<&2, Nat>}, live: {Ed.Slot.lack(i, t) == False{} : Bool}) ->
  {Pl.Places.get(p, k, 5) == Pl.Places.get(q, k, 5) : Maybe<&2, U32>}:
  match i:
    case None{}: K.ft({Pl.Places.get(p, k, 5) == Pl.Places.get(q, k, 5) : Maybe<&2, U32>}, live)
    case Some{+j}:
      +g = K.p2.snd({Ed.Places.slot(q, k) == Some{j} : Maybe<&2, Nat>}, {Pl.Places.get(q, k, 5) == Pl.Places.get(p, k, 5) : Maybe<&2, U32>}, Tr.address(Tr.Slots{p, t, Nil{}}, Tr.Slots{q, u, js}, k, j, Pl.Places.get(p, k, 5), h, (e, {==})))
      Equal.sym(Maybe<&2, U32>, Pl.Places.get(q, k, 5), Pl.Places.get(p, k, 5), g)

def lack.tail(ws: List<&2, Cd.Word32>, +t: Ed.Bodies.Tree(), +p: Pl.Places) ->
  {Ed.Words.lack(ws, True{}, t, p) == True{} : Bool}:
  match ws:
    case Nil{}: {==}
    case Con{Cd.Word32.fn{_}, _}: {==}
    case Con{Cd.Word32.k{_}, _}: {==}
    case Con{Cd.Word32.label{_}, _}: {==}
    case Con{Cd.Word32.high{_, _}, _}: {==}

def lack.head(b: Bool, +ws: List<&2, Cd.Word32>, +t: Ed.Bodies.Tree(), +p: Pl.Places, h: {Ed.Words.lack(ws, b, t, p) == False{} : Bool}) ->
  {b == False{} : Bool}:
  match b:
    case False{}: {==}
    case True{}:
      %lack.tail(ws, t, p) : {_ == False{} : Bool}
      h

def words.same(ws: List<&2, Cd.Word32>, +p: Pl.Places, +t: Ed.Bodies.Tree(), +l: Lb.Labels, +q: Pl.Places, +u: Ed.Bodies.Tree(), +r: Lb.Labels, +js: List<&2, Nat>,
  +h: Tr.Trail<Tr.Slots{p, t, Nil{}}, Tr.Slots{q, u, js}>, +eq: {Lb.Labels.others(l) == Lb.Labels.others(r) : La.Names()},
  +live: {Ed.Words.lack(ws, False{}, t, p) == False{} : Bool}, a: Labels(ws, l), b: Labels(ws, r)) ->
  J.Words.agree(ws, p, q, l, r):
  match ws a b:
    case Nil{} _ _: Unit{}
    case Con{Cd.Word32.k{_}, +rest} Tuple{_, aa} Tuple{_, bb}:
      (Unit{}, words.same(rest, p, t, l, q, u, r, js, h, eq, live, aa, bb))
    case Con{Cd.Word32.label{+k}, +rest} Tuple{x, aa} Tuple{y, bb}:
      (label.same(k, l, r, eq, x, y), words.same(rest, p, t, l, q, u, r, js, h, eq, live, aa, bb))
    case Con{Cd.Word32.high{+k, _}, +rest} Tuple{x, aa} Tuple{y, bb}:
      (label.same(k, l, r, eq, x, y), words.same(rest, p, t, l, q, u, r, js, h, eq, live, aa, bb))
    case Con{Cd.Word32.fn{+f}, +rest} Tuple{_, aa} Tuple{_, bb}:
      +k = Lk.Fn.key(f)
      +i = Ed.Places.slot(p, k)
      +present = lack.head(Ed.Slot.lack(i, t), rest, t, p, live)
      (call.same(k, p, t, q, u, js, h, i, {==}, present),
       words.same(rest, p, t, l, q, u, r, js, h, eq, (%present : {Ed.Words.lack(rest, _, t, p) == False{} : Bool}; live), aa, bb))

def body.same(b: Maybe<&2, Cd.Body>, +p: Pl.Places, +t: Ed.Bodies.Tree(), +l: Lb.Labels, +q: Pl.Places, +u: Ed.Bodies.Tree(), +r: Lb.Labels, +js: List<&2, Nat>,
  h: Tr.Trail<Tr.Slots{p, t, Nil{}}, Tr.Slots{q, u, js}>, eq: {Lb.Labels.others(l) == Lb.Labels.others(r) : La.Names()},
  live: {Ed.Body.lack(b, t, p) == False{} : Bool}, a: Uses(b, l), g: Uses(b, r)) ->
  J.MayWordsAgree(b, p, q, l, r):
  match b:
    case None{}: Unit{}
    case Some{Cd.Body{_, _, _, +ws}}: words.same(ws, p, t, l, q, u, r, js, h, eq, live, a, g)

# Read one slot of the synchronized old host.
def Store() -> Data:
  Bt.BitTree<List<&2, U32>>

def Old(+n: Nat, +i: Nat, +sl: Store(), +p: Pl.Places, +t: Ed.Bodies.Tree(), +l: Lb.Labels) -> Data:
  K.P2(J.SlotsMatch(n, i, sl, t, p, l), K.P2(Resolved(n, i, t, p), Accounted(n, i, t, l)))

def Entry(+i: Nat, +sl: Store(), +p: Pl.Places, +t: Ed.Bodies.Tree(), +l: Lb.Labels) -> Data:
  K.P2({H.Host.slot(sl, i) == Ed.Slot.words(Ed.Bodies.get(t, i), p, l) : List<&2, U32>},
    K.P2({Ed.Body.lack(Ed.Bodies.get(t, i), t, p) == False{} : Bool}, Uses(Ed.Bodies.get(t, i), l)))

def old.at(n: Nat, +i: Nat, +sl: Store(), +p: Pl.Places, +t: Ed.Bodies.Tree(), +l: Lb.Labels, j: Nat,
  h: Old(n, i, sl, p, t, l), hj: {Nat.is_lt(j, n) == True{} : Bool}) ->
  Entry(Nat.add(i, j), sl, p, t, l):
  match n j:
    case 0n +a: K.lt.zero(Entry(Nat.add(i, a), sl, p, t, l), a, hj)
    case 1n+m 0n:
      match h:
        case Tuple{Tuple{slot, _}, Tuple{Tuple{live, _}, Tuple{uses, _}}}:
          %Equal.sym(Nat, Nat.add(i, 0n), i, K.add.zero(i)) : Entry(_, sl, p, t, l)
          (slot, (live, uses))
    case 1n++m 1n++a:
      match h:
        case Tuple{Tuple{_, slots}, Tuple{Tuple{_, live}, Tuple{_, uses}}}:
          %Equal.sym(Nat, Nat.add(i, 1n+a), 1n+Nat.add(i, a), K.add.succ(i, a)) : Entry(_, sl, p, t, l)
          old.at(m, 1n+i, sl, p, t, l, a, (slots, (live, uses)), hj)

def reuse(+i: Nat, +sl: Store(), +p: Pl.Places, +t: Ed.Bodies.Tree(), +l: Lb.Labels, +q: Pl.Places, +u: Ed.Bodies.Tree(), +r: Lb.Labels, +js: List<&2, Nat>,
  h: Tr.Trail<Tr.Slots{p, t, Nil{}}, Tr.Slots{q, u, js}>, eq: {Lb.Labels.others(l) == Lb.Labels.others(r) : La.Names()},
  old: Entry(i, sl, p, t, l), +same: {Ed.Bodies.get(t, i) == Ed.Bodies.get(u, i) : Maybe<&2, Cd.Body>}, b: Uses(Ed.Bodies.get(u, i), r)) ->
  {H.Host.slot(sl, i) == Ed.Slot.words(Ed.Bodies.get(u, i), q, r) : List<&2, U32>}:
  match old:
    case Tuple{slot, Tuple{live, a}}:
      +x = Ed.Bodies.get(t, i)
      +g = body.same(x, p, t, l, q, u, r, js, h, eq, live, a, (%Equal.sym(Maybe<&2, Cd.Body>, x, Ed.Bodies.get(u, i), same) : Uses(_, r); b))
      %same : {H.Host.slot(sl, i) == Ed.Slot.words(_, q, r) : List<&2, U32>}
      Equal.trans(List<&2, U32>, H.Host.slot(sl, i), Ed.Slot.words(x, p, l), Ed.Slot.words(x, q, r), slot, J.slot.words.same(x, p, q, l, r, g))

def clean.slot(+i: Nat, +sl: Store(), +p: Pl.Places, +t: Ed.Bodies.Tree(), +l: Lb.Labels, +q: Pl.Places, +u: Ed.Bodies.Tree(), +r: Lb.Labels, +js: List<&2, Nat>,
  +h: Tr.Trail<Tr.Slots{p, t, Nil{}}, Tr.Slots{q, u, js}>, eq: {Lb.Labels.others(l) == Lb.Labels.others(r) : La.Names()},
  old: Old(Ed.Places.count(p), 0n, sl, p, t, l), b: Uses(Ed.Bodies.get(u, i), r),
  f: {N.fits(Nu.n32(), Ed.Places.count(q)) == True{} : Bool}, hi: {Nat.is_lt(i, Ed.Places.count(q)) == True{} : Bool},
  dirty: Bool, e: {J.InDirty(js, i) == dirty : Bool}) ->
  J.CleanSlot(dirty, i, sl, u, q, r):
  match dirty:
    case True{}: Unit{}
    case False{}:
      +had = Tr.clean(Tr.Slots{p, t, Nil{}}, Tr.Slots{q, u, js}, i, h)(f, hi, e)
      +bound = K.p2.fst({Nat.is_lt(i, Ed.Places.count(p)) == True{} : Bool}, {Ed.Bodies.get(t, i) == Ed.Bodies.get(u, i) : Maybe<&2, Cd.Body>}, had)
      +same = K.p2.snd({Nat.is_lt(i, Ed.Places.count(p)) == True{} : Bool}, {Ed.Bodies.get(t, i) == Ed.Bodies.get(u, i) : Maybe<&2, Cd.Body>}, had)
      reuse(i, sl, p, t, l, q, u, r, js, h, eq, old.at(Ed.Places.count(p), 0n, sl, p, t, l, i, old, bound), same, b)

def clean.match(n: Nat, +i: Nat, +sl: Store(), +p: Pl.Places, +t: Ed.Bodies.Tree(), +l: Lb.Labels, +q: Pl.Places, +u: Ed.Bodies.Tree(), +r: Lb.Labels, +js: List<&2, Nat>,
  +h: Tr.Trail<Tr.Slots{p, t, Nil{}}, Tr.Slots{q, u, js}>, +eq: {Lb.Labels.others(l) == Lb.Labels.others(r) : La.Names()},
  +old: Old(Ed.Places.count(p), 0n, sl, p, t, l), a: Accounted(n, i, u, r),
  +f: {N.fits(Nu.n32(), Ed.Places.count(q)) == True{} : Bool}, +end: {Nat.add(i, n) == Ed.Places.count(q) : Nat}) ->
  J.CleanMatch(n, i, js, sl, u, q, r):
  match n a:
    case 0n _: Unit{}
    case 1n++m Tuple{b, rest}:
      +next = K.sym_trans(Nat, Nat.add(i, 1n+m), 1n+Nat.add(i, m), Ed.Places.count(q), K.add.succ(i, m), end)
      +hi : {Nat.is_lt(i, Ed.Places.count(q)) == True{} : Bool} =
        (%next : {Nat.is_lt(i, _) == True{} : Bool}; K.le.lt(i, 1n+Nat.add(i, m), K.le.both(i, Nat.add(i, m), K.le.add(i, m))))
      (clean.slot(i, sl, p, t, l, q, u, r, js, h, eq, old, b, f, hi, J.InDirty(js, i), {==}),
       clean.match(m, 1n+i, sl, p, t, l, q, u, r, js, h, eq, old, rest, f, next))
