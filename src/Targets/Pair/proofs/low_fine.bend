# What the invariant of the ghost state keeps when a private range, a handle or a slot changes
# ============================================================================================

import Base
import ../../../Shared/tree.bend as Tr
import ../../../Shared/tree_nat.bend as Tn
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/tree_nat.bend as Tp
import ../../../Shared/proofs/tree_nat_all.bend as Ta
import ../../../Shared/proofs/tree_nat_got.bend as Tg
import ../../shared/target.bend as T
import ../Model/host.bend as H
import ../Model/raw.bend as Raw
import ../control.bend as Ct
import ./erase.bend as Er
import ./low_core.bend as Co

# A property from one lookup in a tree
# ------------------------------------
# A lemma that is handed to a template can not speak of a lookup, so each tree below has its own walk (go) over the lookups of tree_nat_got.bend

# the facts h on the values t, together
type Know<-A: Data, -P: @-t: A -> Data> is Data:
  Know{t: A, h: P(t)}

def eq.flip(a: Nat, b: Nat, h: {Nat.is_eq(a, b) == False{} : Bool}) -> {Nat.is_eq(b, a) == False{} : Bool}:
  match a b:
    case 0n 0n: h
    case 0n 1n+_: {==}
    case 1n+_ 0n: {==}
    case 1n+p 1n+q: eq.flip(p, q, h)

def eq.no(-G: Type, +a: Nat, h: {Nat.is_eq(a, a) == False{} : Bool}) -> G:
  K.ft(G, Equal.trans(Bool, True{}, Nat.is_eq(a, a), False{}, Equal.sym(Bool, Nat.is_eq(a, a), True{}, K.eq.refl(a)), h))

# A new handle
# ------------

type New is Data:
  New{i: T.Bytes(), holds: Tr.Tree<Maybe<&2, Co.Hold>>, top: Nat, privs: Tr.Tree<Maybe<&2, Co.Priv>>, a: Nat, bs: T.Bytes()}

def New.Old(t: New) -> Data:
  match t:
    case New{+i, +hs, +top, +ps, _, _}: Ta.All(Co.Priv, ps, Co.PrivOk(i, hs, 1n+top))

def New.tree(c: Know<New, New.Old>) -> Tr.Tree<Maybe<&2, Co.Priv>>:
  match c:
    case Know{New{_, _, top, ps, a, bs}, _}: Tn.Tree.nat.add(~Co.Priv, ps, a, Co.Priv{1n+top, bs})

def New.Ok(c: Know<New, New.Old>, +j: Nat, v: Co.Priv) -> Data:
  match c:
    case Know{New{+i, +hs, +top, _, +a, +bs}, _}: Co.PrivOk(i, Tn.Tree.nat.add(~Co.Hold, hs, 1n+top, Co.Hold{bs, a}), 2n+top, j, v)

def new.keep(+i: T.Bytes(), +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +top: Nat, +a: Nat, +bs: T.Bytes(), +j: Nat, v: Co.Priv, h: Co.PrivOk(i, hs, 1n+top, j, v)) -> Co.PrivOk(i, Tn.Tree.nat.add(~Co.Hold, hs, 1n+top, Co.Hold{bs, a}), 2n+top, j, v):
  match v h:
    case Co.Priv{0n, _} e: e
    case Co.Priv{1n+(+k), +b} Tuple{+lt, e}:
      (K.lt.succ(1n+k, 1n+top, lt), Equal.trans(Maybe<&2, Co.Hold>, Tn.Tree.nat.get(~Co.Hold, Tn.Tree.nat.add(~Co.Hold, hs, 1n+top, Co.Hold{bs, a}), 1n+k), Tn.Tree.nat.get(~Co.Hold, hs, 1n+k), Some{Co.Hold{b, j}},
        Tp.get.other(~Co.Hold, hs, 1n+top, 1n+k, Co.Hold{bs, a}, eq.flip(1n+k, 1n+top, K.lt.ne(1n+k, 1n+top, lt))), e))

def new.at(b: Bool, +i: T.Bytes(), +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +top: Nat, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +a: Nat, +bs: T.Bytes(), +j: Nat, +v: Co.Priv, +eb: {Nat.is_eq(a, j) == b : Bool},
  e: {Tn.Tree.nat.get(~Co.Priv, Tn.Tree.nat.add(~Co.Priv, ps, a, Co.Priv{1n+top, bs}), j) == Some{v} : Maybe<&2, Co.Priv>}, h: Ta.All(Co.Priv, ps, Co.PrivOk(i, hs, 1n+top))) ->
  Co.PrivOk(i, Tn.Tree.nat.add(~Co.Hold, hs, 1n+top, Co.Hold{bs, a}), 2n+top, j, v):
  match b:
    case True{}:
      +ej = K.eq.nat(a, j, eb)
      +ev = K.some.inj(Co.Priv, Co.Priv{1n+top, bs}, v, Equal.trans(Maybe<&2, Co.Priv>, Some{Co.Priv{1n+top, bs}}, Tn.Tree.nat.get(~Co.Priv, Tn.Tree.nat.add(~Co.Priv, ps, a, Co.Priv{1n+top, bs}), a), Some{v},
        Equal.sym(Maybe<&2, Co.Priv>, Tn.Tree.nat.get(~Co.Priv, Tn.Tree.nat.add(~Co.Priv, ps, a, Co.Priv{1n+top, bs}), a), Some{Co.Priv{1n+top, bs}}, Tp.get.same(~Co.Priv, ps, a, Co.Priv{1n+top, bs})),
        (%Equal.sym(Nat, a, j, ej) : {Tn.Tree.nat.get(~Co.Priv, Tn.Tree.nat.add(~Co.Priv, ps, a, Co.Priv{1n+top, bs}), _) == Some{v} : Maybe<&2, Co.Priv>}; e)))
      %ev : Co.PrivOk(i, Tn.Tree.nat.add(~Co.Hold, hs, 1n+top, Co.Hold{bs, a}), 2n+top, j, _)
      %ej : Co.PrivOk(i, Tn.Tree.nat.add(~Co.Hold, hs, 1n+top, Co.Hold{bs, a}), 2n+top, _, Co.Priv{1n+top, bs})
      (K.lt.next(1n+top), Tp.get.same(~Co.Hold, hs, 1n+top, Co.Hold{bs, a}))
    case False{}:
      new.keep(i, hs, top, a, bs, j, v, Tg.one.got(~Co.Priv, ps, Co.PrivOk(i, hs, 1n+top), j, v,
        Equal.trans(Maybe<&2, Co.Priv>, Tn.Tree.nat.get(~Co.Priv, ps, j), Tn.Tree.nat.get(~Co.Priv, Tn.Tree.nat.add(~Co.Priv, ps, a, Co.Priv{1n+top, bs}), j), Some{v},
          Equal.sym(Maybe<&2, Co.Priv>, Tn.Tree.nat.get(~Co.Priv, Tn.Tree.nat.add(~Co.Priv, ps, a, Co.Priv{1n+top, bs}), j), Tn.Tree.nat.get(~Co.Priv, ps, j), Tp.get.other(~Co.Priv, ps, a, j, Co.Priv{1n+top, bs}, eb)), e), h))

def new.each(+c: Know<New, New.Old>, +j: Nat, +v: Co.Priv, e: {Tn.Tree.nat.get(~Co.Priv, New.tree(c), j) == Some{v} : Maybe<&2, Co.Priv>}) -> New.Ok(c, j, v):
  match c:
    case Know{New{+i, +hs, +top, +ps, +a, +bs}, +h}: new.at(Nat.is_eq(a, j), i, hs, top, ps, a, bs, j, v, {==}, e, h)

def new.here(x: Maybe<&2, Co.Priv>, +i: Nat, +c: Know<New, New.Old>, at: {Tn.Tree.nat.get(~Co.Priv, New.tree(c), i) == x : Maybe<&2, Co.Priv>}) -> Ta.Holds(Co.Priv, x, v => New.Ok(c, i, v)):
  match x:
    case None{}: Unit{}
    case Some{+v}: (new.each(c, i, v, at), Unit{})

def new.go(t: Tr.Tree<Maybe<&2, Co.Priv>>, +c: Know<New, New.Old>, +cs: List<&2, Bool>, +e: {Tg.part(~Co.Priv, New.tree(c), cs) == t : Tr.Tree<Maybe<&2, Co.Priv>>}) -> Ta.All(Co.Priv, t, k => v => New.Ok(c, Tg.climb(cs, k), v)):
  match t:
    case Tr.Tree.none{}: Unit{}
    case Tr.Tree.node{+x, +l, +r}:
      (new.here(x, Tg.climb(cs, 0n), c, Equal.trans(Maybe<&2, Co.Priv>, Tn.Tree.nat.get(~Co.Priv, New.tree(c), Tg.climb(cs, 0n)), Tn.Tree.nat.get(~Co.Priv, Tg.part(~Co.Priv, New.tree(c), cs), 0n), x, Tg.get.part(~Co.Priv, New.tree(c), cs, 0n),
          Equal.cong(Tr.Tree<Maybe<&2, Co.Priv>>, Maybe<&2, Co.Priv>, z => Tn.Tree.nat.get(~Co.Priv, z, 0n), Tg.part(~Co.Priv, New.tree(c), cs), Tr.Tree.node{x, l, r}, e))),
        (new.go(l, c, Con{False{}, cs}, Equal.cong(Tr.Tree<Maybe<&2, Co.Priv>>, Tr.Tree<Maybe<&2, Co.Priv>>, z => Tg.side(~Co.Priv, False{}, z), Tg.part(~Co.Priv, New.tree(c), cs), Tr.Tree.node{x, l, r}, e)),
          new.go(r, c, Con{True{}, cs}, Equal.cong(Tr.Tree<Maybe<&2, Co.Priv>>, Tr.Tree<Maybe<&2, Co.Priv>>, z => Tg.side(~Co.Priv, True{}, z), Tg.part(~Co.Priv, New.tree(c), cs), Tr.Tree.node{x, l, r}, e))))

def new.of(+c: Know<New, New.Old>) -> Ta.All(Co.Priv, New.tree(c), k => v => New.Ok(c, k, v)):
  new.go(New.tree(c), c, Nil{}, {==})

# LAW: the newest handle for a range
def new.all(+i: T.Bytes(), +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +top: Nat, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +a: Nat, +bs: T.Bytes(), h: Ta.All(Co.Priv, ps, Co.PrivOk(i, hs, 1n+top))) ->
  Ta.All(Co.Priv, Tn.Tree.nat.add(~Co.Priv, ps, a, Co.Priv{1n+top, bs}), Co.PrivOk(i, Tn.Tree.nat.add(~Co.Hold, hs, 1n+top, Co.Hold{bs, a}), 2n+top)):
  new.of(Know{New{i, hs, top, ps, a, bs}, h})

# A handle that goes
# ------------------

def place(h: Co.Hold) -> Nat:
  match h:
    case Co.Hold{_, a}: a

type Gone is Data:
  Gone{i: T.Bytes(), holds: Tr.Tree<Maybe<&2, Co.Hold>>, top: Nat, privs: Tr.Tree<Maybe<&2, Co.Priv>>, a: Nat, h: Nat, bs: T.Bytes()}

def Gone.Old(t: Gone) -> Data:
  match t:
    case Gone{+i, +hs, +top, +ps, +a, +h, +bs}: K.P2(Ta.All(Co.Priv, ps, Co.PrivOk(i, hs, top)), {Tn.Tree.nat.get(~Co.Hold, hs, 1n+h) == Some{Co.Hold{bs, a}} : Maybe<&2, Co.Hold>})

def Gone.tree(c: Know<Gone, Gone.Old>) -> Tr.Tree<Maybe<&2, Co.Priv>>:
  match c:
    case Know{Gone{_, _, _, ps, a, _, _}, _}: Ct.Tree.erase(~Co.Priv, ps, a)

def without(+hs: Tr.Tree<Maybe<&2, Co.Hold>>, +h: Nat) -> Tr.Tree<Maybe<&2, Co.Hold>>:
  Tn.Tree.nat.set(~Maybe<&2, Co.Hold>, ~None{}, hs, h, None{})

def Gone.Ok(c: Know<Gone, Gone.Old>, +j: Nat, v: Co.Priv) -> Data:
  match c:
    case Know{Gone{+i, +hs, +top, _, _, +h, _}, _}: Co.PrivOk(i, without(hs, 1n+h), top, j, v)

def gone.apart(b: Bool, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +a: Nat, +h: Nat, +bs: T.Bytes(), +j: Nat, +k: Nat, +c: T.Bytes(), +ne: {Nat.is_eq(a, j) == False{} : Bool}, +eb: {Nat.is_eq(h, k) == b : Bool},
  +ea: {Tn.Tree.nat.get(~Co.Hold, hs, 1n+h) == Some{Co.Hold{bs, a}} : Maybe<&2, Co.Hold>}, +ek: {Tn.Tree.nat.get(~Co.Hold, hs, 1n+k) == Some{Co.Hold{c, j}} : Maybe<&2, Co.Hold>}) ->
  {Tn.Tree.nat.get(~Co.Hold, without(hs, 1n+h), 1n+k) == Some{Co.Hold{c, j}} : Maybe<&2, Co.Hold>}:
  match b:
    case True{}:
      +same = K.some.inj(Co.Hold, Co.Hold{bs, a}, Co.Hold{c, j}, Equal.trans(Maybe<&2, Co.Hold>, Some{Co.Hold{bs, a}}, Tn.Tree.nat.get(~Co.Hold, hs, 1n+h), Some{Co.Hold{c, j}},
        Equal.sym(Maybe<&2, Co.Hold>, Tn.Tree.nat.get(~Co.Hold, hs, 1n+h), Some{Co.Hold{bs, a}}, ea),
        (%Equal.sym(Nat, h, k, K.eq.nat(h, k, eb)) : {Tn.Tree.nat.get(~Co.Hold, hs, 1n+_) == Some{Co.Hold{c, j}} : Maybe<&2, Co.Hold>}; ek)))
      eq.no({Tn.Tree.nat.get(~Co.Hold, without(hs, 1n+h), 1n+k) == Some{Co.Hold{c, j}} : Maybe<&2, Co.Hold>}, a,
        (%Equal.sym(Nat, a, j, Equal.cong(Co.Hold, Nat, z => place(z), Co.Hold{bs, a}, Co.Hold{c, j}, same)) : {Nat.is_eq(a, _) == False{} : Bool}; ne))
    case False{}:
      Equal.trans(Maybe<&2, Co.Hold>, Tn.Tree.nat.get(~Co.Hold, without(hs, 1n+h), 1n+k), Tn.Tree.nat.get(~Co.Hold, hs, 1n+k), Some{Co.Hold{c, j}},
        Tp.nat.other(~Maybe<&2, Co.Hold>, ~None{}, hs, 1n+h, 1n+k, None{}, eb), ek)

def gone.keep(+i: T.Bytes(), +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +top: Nat, +a: Nat, +h: Nat, +bs: T.Bytes(), +j: Nat, v: Co.Priv, +ne: {Nat.is_eq(a, j) == False{} : Bool},
  +ea: {Tn.Tree.nat.get(~Co.Hold, hs, 1n+h) == Some{Co.Hold{bs, a}} : Maybe<&2, Co.Hold>}, old: Co.PrivOk(i, hs, top, j, v)) -> Co.PrivOk(i, without(hs, 1n+h), top, j, v):
  match v old:
    case Co.Priv{0n, _} e: e
    case Co.Priv{1n+(+k), +c} Tuple{lt, e}: (lt, gone.apart(Nat.is_eq(h, k), hs, a, h, bs, j, k, c, ne, {==}, ea, e))

def gone.at(b: Bool, +i: T.Bytes(), +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +top: Nat, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +a: Nat, +h: Nat, +bs: T.Bytes(), +j: Nat, +v: Co.Priv, +eb: {Nat.is_eq(a, j) == b : Bool},
  +e: {Tn.Tree.nat.get(~Co.Priv, Ct.Tree.erase(~Co.Priv, ps, a), j) == Some{v} : Maybe<&2, Co.Priv>}, old: Ta.All(Co.Priv, ps, Co.PrivOk(i, hs, top)),
  +ea: {Tn.Tree.nat.get(~Co.Hold, hs, 1n+h) == Some{Co.Hold{bs, a}} : Maybe<&2, Co.Hold>}) -> Co.PrivOk(i, without(hs, 1n+h), top, j, v):
  match b:
    case True{}:
      K.none.some(Co.Priv, Co.PrivOk(i, without(hs, 1n+h), top, j, v), v, Equal.trans(Maybe<&2, Co.Priv>, None{}, Tn.Tree.nat.get(~Co.Priv, Ct.Tree.erase(~Co.Priv, ps, a), a), Some{v},
        Equal.sym(Maybe<&2, Co.Priv>, Tn.Tree.nat.get(~Co.Priv, Ct.Tree.erase(~Co.Priv, ps, a), a), None{}, Er.erase.same(~Co.Priv, ps, a)),
        (%Equal.sym(Nat, a, j, K.eq.nat(a, j, eb)) : {Tn.Tree.nat.get(~Co.Priv, Ct.Tree.erase(~Co.Priv, ps, a), _) == Some{v} : Maybe<&2, Co.Priv>}; e)))
    case False{}:
      gone.keep(i, hs, top, a, h, bs, j, v, eb, ea, Tg.one.got(~Co.Priv, ps, Co.PrivOk(i, hs, top), j, v,
        Equal.trans(Maybe<&2, Co.Priv>, Tn.Tree.nat.get(~Co.Priv, ps, j), Tn.Tree.nat.get(~Co.Priv, Ct.Tree.erase(~Co.Priv, ps, a), j), Some{v},
          Equal.sym(Maybe<&2, Co.Priv>, Tn.Tree.nat.get(~Co.Priv, Ct.Tree.erase(~Co.Priv, ps, a), j), Tn.Tree.nat.get(~Co.Priv, ps, j), Er.erase.other(~Co.Priv, ps, a, j, eb)), e), old))

def gone.each(+c: Know<Gone, Gone.Old>, +j: Nat, +v: Co.Priv, e: {Tn.Tree.nat.get(~Co.Priv, Gone.tree(c), j) == Some{v} : Maybe<&2, Co.Priv>}) -> Gone.Ok(c, j, v):
  match c:
    case Know{Gone{+i, +hs, +top, +ps, +a, +h, +bs}, Tuple{+old, +ea}}: gone.at(Nat.is_eq(a, j), i, hs, top, ps, a, h, bs, j, v, {==}, e, old, ea)

def gone.here(x: Maybe<&2, Co.Priv>, +i: Nat, +c: Know<Gone, Gone.Old>, at: {Tn.Tree.nat.get(~Co.Priv, Gone.tree(c), i) == x : Maybe<&2, Co.Priv>}) -> Ta.Holds(Co.Priv, x, v => Gone.Ok(c, i, v)):
  match x:
    case None{}: Unit{}
    case Some{+v}: (gone.each(c, i, v, at), Unit{})

def gone.go(t: Tr.Tree<Maybe<&2, Co.Priv>>, +c: Know<Gone, Gone.Old>, +cs: List<&2, Bool>, +e: {Tg.part(~Co.Priv, Gone.tree(c), cs) == t : Tr.Tree<Maybe<&2, Co.Priv>>}) -> Ta.All(Co.Priv, t, k => v => Gone.Ok(c, Tg.climb(cs, k), v)):
  match t:
    case Tr.Tree.none{}: Unit{}
    case Tr.Tree.node{+x, +l, +r}:
      (gone.here(x, Tg.climb(cs, 0n), c, Equal.trans(Maybe<&2, Co.Priv>, Tn.Tree.nat.get(~Co.Priv, Gone.tree(c), Tg.climb(cs, 0n)), Tn.Tree.nat.get(~Co.Priv, Tg.part(~Co.Priv, Gone.tree(c), cs), 0n), x, Tg.get.part(~Co.Priv, Gone.tree(c), cs, 0n),
          Equal.cong(Tr.Tree<Maybe<&2, Co.Priv>>, Maybe<&2, Co.Priv>, z => Tn.Tree.nat.get(~Co.Priv, z, 0n), Tg.part(~Co.Priv, Gone.tree(c), cs), Tr.Tree.node{x, l, r}, e))),
        (gone.go(l, c, Con{False{}, cs}, Equal.cong(Tr.Tree<Maybe<&2, Co.Priv>>, Tr.Tree<Maybe<&2, Co.Priv>>, z => Tg.side(~Co.Priv, False{}, z), Tg.part(~Co.Priv, Gone.tree(c), cs), Tr.Tree.node{x, l, r}, e)),
          gone.go(r, c, Con{True{}, cs}, Equal.cong(Tr.Tree<Maybe<&2, Co.Priv>>, Tr.Tree<Maybe<&2, Co.Priv>>, z => Tg.side(~Co.Priv, True{}, z), Tg.part(~Co.Priv, Gone.tree(c), cs), Tr.Tree.node{x, l, r}, e))))

def gone.of(+c: Know<Gone, Gone.Old>) -> Ta.All(Co.Priv, Gone.tree(c), k => v => Gone.Ok(c, k, v)):
  gone.go(Gone.tree(c), c, Nil{}, {==})

# LAW: a range and its handle go together
def gone.all(+i: T.Bytes(), +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +top: Nat, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +a: Nat, +h: Nat, +bs: T.Bytes(), old: Ta.All(Co.Priv, ps, Co.PrivOk(i, hs, top)),
  ea: {Tn.Tree.nat.get(~Co.Hold, hs, 1n+h) == Some{Co.Hold{bs, a}} : Maybe<&2, Co.Hold>}) -> Ta.All(Co.Priv, Ct.Tree.erase(~Co.Priv, ps, a), Co.PrivOk(i, without(hs, 1n+h), top)):
  gone.of(Know{Gone{i, hs, top, ps, a, h, bs}, (old, ea)})

# A slot that changes
# -------------------

type Edit<-V: Data> is Data:
  Edit.same{}
  Edit.put{x: Maybe<&2, V>}

def edit(~V: Data, t: Tr.Tree<Maybe<&2, V>>, +k: Nat, e: Edit<V>) -> Tr.Tree<Maybe<&2, V>>:
  match e:
    case Edit.same{}: t
    case Edit.put{x}: Tn.Tree.nat.set(~Maybe<&2, V>, ~None{}, t, k, x)

def edit.other(~V: Data, +t: Tr.Tree<Maybe<&2, V>>, +k: Nat, e: Edit<V>, +j: Nat, ne: {Nat.is_eq(k, j) == False{} : Bool}) -> {Tn.Tree.nat.get(~V, edit(~V, t, k, e), j) == Tn.Tree.nat.get(~V, t, j) : Maybe<&2, V>}:
  match e:
    case Edit.same{}: {==}
    case Edit.put{+x}: Tp.nat.other(~Maybe<&2, V>, ~None{}, t, k, j, x, ne)

type Turn<-X: Data> is Data:
  Turn{cells: Tr.Tree<Maybe<&2, Co.Cell<X>>>, actors: Tr.Tree<Maybe<&2, H.Actor<X>>>, raws: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, k: Nat, c: Co.Cell<X>, ea: Edit<H.Actor<X>>, es: Edit<Raw.Raw.Slot<X>>}

def Turn.Old(~X: Data, t: Turn<X>) -> Data:
  match t:
    case Turn{+cs, +as, +ss, +k, +c, +ea, +es}: K.P2(Ta.All(Co.Cell<X>, cs, Co.CellOk(~X, as, ss)), Co.CellOk(~X, edit(~H.Actor<X>, as, k, ea), edit(~Raw.Raw.Slot<X>, ss, k, es), k, c))

def Turn.tree(~X: Data, c: Know<Turn<X>, t => Turn.Old(~X, t)>) -> Tr.Tree<Maybe<&2, Co.Cell<X>>>:
  match c:
    case Know{Turn{cs, _, _, k, c, _, _}, _}: Tn.Tree.nat.add(~Co.Cell<X>, cs, k, c)

def Turn.Ok(~X: Data, c: Know<Turn<X>, t => Turn.Old(~X, t)>, +j: Nat, +v: Co.Cell<X>) -> Data:
  match c:
    case Know{Turn{_, +as, +ss, +k, _, +ea, +es}, _}: Co.CellOk(~X, edit(~H.Actor<X>, as, k, ea), edit(~Raw.Raw.Slot<X>, ss, k, es), j, v)

def turn.keep(~X: Data, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +k: Nat, +ea: Edit<H.Actor<X>>, +es: Edit<Raw.Raw.Slot<X>>, +j: Nat, +v: Co.Cell<X>, +ne: {Nat.is_eq(k, j) == False{} : Bool},
  h: Co.CellOk(~X, as, ss, j, v)) -> Co.CellOk(~X, edit(~H.Actor<X>, as, k, ea), edit(~Raw.Raw.Slot<X>, ss, k, es), j, v):
  match h:
    case Tuple{a, s}:
      (Equal.trans(Maybe<&2, H.Actor<X>>, Tn.Tree.nat.get(~H.Actor<X>, edit(~H.Actor<X>, as, k, ea), j), Tn.Tree.nat.get(~H.Actor<X>, as, j), Co.Cell.actor(X, v), edit.other(~H.Actor<X>, as, k, ea, j, ne), a),
        Equal.trans(Maybe<&2, Raw.Raw.Slot<X>>, Tn.Tree.nat.get(~Raw.Raw.Slot<X>, edit(~Raw.Raw.Slot<X>, ss, k, es), j), Tn.Tree.nat.get(~Raw.Raw.Slot<X>, ss, j), Co.Cell.raw(X, v), edit.other(~Raw.Raw.Slot<X>, ss, k, es, j, ne), s))

def turn.at(~X: Data, b: Bool, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +k: Nat, +c: Co.Cell<X>, +ea: Edit<H.Actor<X>>, +es: Edit<Raw.Raw.Slot<X>>, +j: Nat, +v: Co.Cell<X>,
  +eb: {Nat.is_eq(k, j) == b : Bool}, +e: {Tn.Tree.nat.get(~Co.Cell<X>, Tn.Tree.nat.add(~Co.Cell<X>, cs, k, c), j) == Some{v} : Maybe<&2, Co.Cell<X>>},
  old: Ta.All(Co.Cell<X>, cs, Co.CellOk(~X, as, ss)), new: Co.CellOk(~X, edit(~H.Actor<X>, as, k, ea), edit(~Raw.Raw.Slot<X>, ss, k, es), k, c)) ->
  Co.CellOk(~X, edit(~H.Actor<X>, as, k, ea), edit(~Raw.Raw.Slot<X>, ss, k, es), j, v):
  match b:
    case True{}:
      +ej = K.eq.nat(k, j, eb)
      +ev = K.some.inj(Co.Cell<X>, c, v, Equal.trans(Maybe<&2, Co.Cell<X>>, Some{c}, Tn.Tree.nat.get(~Co.Cell<X>, Tn.Tree.nat.add(~Co.Cell<X>, cs, k, c), k), Some{v},
        Equal.sym(Maybe<&2, Co.Cell<X>>, Tn.Tree.nat.get(~Co.Cell<X>, Tn.Tree.nat.add(~Co.Cell<X>, cs, k, c), k), Some{c}, Tp.get.same(~Co.Cell<X>, cs, k, c)),
        (%Equal.sym(Nat, k, j, ej) : {Tn.Tree.nat.get(~Co.Cell<X>, Tn.Tree.nat.add(~Co.Cell<X>, cs, k, c), _) == Some{v} : Maybe<&2, Co.Cell<X>>}; e)))
      %ev : Co.CellOk(~X, edit(~H.Actor<X>, as, k, ea), edit(~Raw.Raw.Slot<X>, ss, k, es), j, _)
      %ej : Co.CellOk(~X, edit(~H.Actor<X>, as, k, ea), edit(~Raw.Raw.Slot<X>, ss, k, es), _, c)
      new
    case False{}:
      turn.keep(~X, as, ss, k, ea, es, j, v, eb, Tg.one.got(~Co.Cell<X>, cs, Co.CellOk(~X, as, ss), j, v,
        Equal.trans(Maybe<&2, Co.Cell<X>>, Tn.Tree.nat.get(~Co.Cell<X>, cs, j), Tn.Tree.nat.get(~Co.Cell<X>, Tn.Tree.nat.add(~Co.Cell<X>, cs, k, c), j), Some{v},
          Equal.sym(Maybe<&2, Co.Cell<X>>, Tn.Tree.nat.get(~Co.Cell<X>, Tn.Tree.nat.add(~Co.Cell<X>, cs, k, c), j), Tn.Tree.nat.get(~Co.Cell<X>, cs, j), Tp.get.other(~Co.Cell<X>, cs, k, j, c, eb)), e), old))

def turn.each(~X: Data, +c: Know<Turn<X>, t => Turn.Old(~X, t)>, +j: Nat, +v: Co.Cell<X>, e: {Tn.Tree.nat.get(~Co.Cell<X>, Turn.tree(~X, c), j) == Some{v} : Maybe<&2, Co.Cell<X>>}) -> Turn.Ok(~X, c, j, v):
  match c:
    case Know{Turn{+cs, +as, +ss, +k, +c, +ea, +es}, Tuple{+old, +new}}: turn.at(~X, Nat.is_eq(k, j), cs, as, ss, k, c, ea, es, j, v, {==}, e, old, new)

def turn.here(~X: Data, x: Maybe<&2, Co.Cell<X>>, +i: Nat, +c: Know<Turn<X>, t => Turn.Old(~X, t)>, at: {Tn.Tree.nat.get(~Co.Cell<X>, Turn.tree(~X, c), i) == x : Maybe<&2, Co.Cell<X>>}) -> Ta.Holds(Co.Cell<X>, x, v => Turn.Ok(~X, c, i, v)):
  match x:
    case None{}: Unit{}
    case Some{+v}: (turn.each(~X, c, i, v, at), Unit{})

def turn.go(~X: Data, t: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +c: Know<Turn<X>, t => Turn.Old(~X, t)>, +cs: List<&2, Bool>, +e: {Tg.part(~Co.Cell<X>, Turn.tree(~X, c), cs) == t : Tr.Tree<Maybe<&2, Co.Cell<X>>>}) -> Ta.All(Co.Cell<X>, t, k => v => Turn.Ok(~X, c, Tg.climb(cs, k), v)):
  match t:
    case Tr.Tree.none{}: Unit{}
    case Tr.Tree.node{+x, +l, +r}:
      (turn.here(~X, x, Tg.climb(cs, 0n), c, Equal.trans(Maybe<&2, Co.Cell<X>>, Tn.Tree.nat.get(~Co.Cell<X>, Turn.tree(~X, c), Tg.climb(cs, 0n)), Tn.Tree.nat.get(~Co.Cell<X>, Tg.part(~Co.Cell<X>, Turn.tree(~X, c), cs), 0n), x, Tg.get.part(~Co.Cell<X>, Turn.tree(~X, c), cs, 0n),
          Equal.cong(Tr.Tree<Maybe<&2, Co.Cell<X>>>, Maybe<&2, Co.Cell<X>>, z => Tn.Tree.nat.get(~Co.Cell<X>, z, 0n), Tg.part(~Co.Cell<X>, Turn.tree(~X, c), cs), Tr.Tree.node{x, l, r}, e))),
        (turn.go(~X, l, c, Con{False{}, cs}, Equal.cong(Tr.Tree<Maybe<&2, Co.Cell<X>>>, Tr.Tree<Maybe<&2, Co.Cell<X>>>, z => Tg.side(~Co.Cell<X>, False{}, z), Tg.part(~Co.Cell<X>, Turn.tree(~X, c), cs), Tr.Tree.node{x, l, r}, e)),
          turn.go(~X, r, c, Con{True{}, cs}, Equal.cong(Tr.Tree<Maybe<&2, Co.Cell<X>>>, Tr.Tree<Maybe<&2, Co.Cell<X>>>, z => Tg.side(~Co.Cell<X>, True{}, z), Tg.part(~Co.Cell<X>, Turn.tree(~X, c), cs), Tr.Tree.node{x, l, r}, e))))

def turn.of(~X: Data, +c: Know<Turn<X>, t => Turn.Old(~X, t)>) -> Ta.All(Co.Cell<X>, Turn.tree(~X, c), k => v => Turn.Ok(~X, c, k, v)):
  turn.go(~X, Turn.tree(~X, c), c, Nil{}, {==})

# LAW: the trees of a slot change together
def turn.all(~X: Data, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +k: Nat, +c: Co.Cell<X>, +ea: Edit<H.Actor<X>>, +es: Edit<Raw.Raw.Slot<X>>,
  old: Ta.All(Co.Cell<X>, cs, Co.CellOk(~X, as, ss)), new: Co.CellOk(~X, edit(~H.Actor<X>, as, k, ea), edit(~Raw.Raw.Slot<X>, ss, k, es), k, c)) ->
  Ta.All(Co.Cell<X>, Tn.Tree.nat.add(~Co.Cell<X>, cs, k, c), Co.CellOk(~X, edit(~H.Actor<X>, as, k, ea), edit(~Raw.Raw.Slot<X>, ss, k, es))):
  turn.of(~X, Know{Turn{cs, as, ss, k, c, ea, es}, (old, new)})

# The cover
# ---------

type Lid<-X: Data> is Data:
  Lid{cells: Tr.Tree<Maybe<&2, Co.Cell<X>>>, raws: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, k: Nat, c: Co.Cell<X>, es: Edit<Raw.Raw.Slot<X>>}

def Lid.Old(~X: Data, t: Lid<X>) -> Data:
  match t:
    case Lid{+cs, +ss, _, _, _}: Ta.All(Raw.Raw.Slot<X>, ss, Co.Cover(~X, cs))

def Lid.tree(~X: Data, c: Know<Lid<X>, t => Lid.Old(~X, t)>) -> Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>:
  match c:
    case Know{Lid{_, ss, k, _, es}, _}: edit(~Raw.Raw.Slot<X>, ss, k, es)

def Lid.Ok(~X: Data, c: Know<Lid<X>, t => Lid.Old(~X, t)>, +j: Nat, v: Raw.Raw.Slot<X>) -> Data:
  match c:
    case Know{Lid{+cs, _, +k, +c, _}, _}: Co.Cover(~X, Tn.Tree.nat.add(~Co.Cell<X>, cs, k, c), j, v)

def lid.at(~X: Data, b: Bool, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +k: Nat, +c: Co.Cell<X>, +es: Edit<Raw.Raw.Slot<X>>, +j: Nat, +v: Raw.Raw.Slot<X>,
  +eb: {Nat.is_eq(k, j) == b : Bool}, e: {Tn.Tree.nat.get(~Raw.Raw.Slot<X>, edit(~Raw.Raw.Slot<X>, ss, k, es), j) == Some{v} : Maybe<&2, Raw.Raw.Slot<X>>},
  old: Ta.All(Raw.Raw.Slot<X>, ss, Co.Cover(~X, cs))) -> {Maybe.is_some(&2, Co.Cell<X>, Tn.Tree.nat.get(~Co.Cell<X>, Tn.Tree.nat.add(~Co.Cell<X>, cs, k, c), j)) == True{} : Bool}:
  match b:
    case True{}:
      %K.eq.nat(k, j, eb) : {Maybe.is_some(&2, Co.Cell<X>, Tn.Tree.nat.get(~Co.Cell<X>, Tn.Tree.nat.add(~Co.Cell<X>, cs, k, c), _)) == True{} : Bool}
      Equal.cong(Maybe<&2, Co.Cell<X>>, Bool, z => Maybe.is_some(&2, Co.Cell<X>, z), Tn.Tree.nat.get(~Co.Cell<X>, Tn.Tree.nat.add(~Co.Cell<X>, cs, k, c), k), Some{c}, Tp.get.same(~Co.Cell<X>, cs, k, c))
    case False{}:
      Equal.trans(Bool, Maybe.is_some(&2, Co.Cell<X>, Tn.Tree.nat.get(~Co.Cell<X>, Tn.Tree.nat.add(~Co.Cell<X>, cs, k, c), j)), Maybe.is_some(&2, Co.Cell<X>, Tn.Tree.nat.get(~Co.Cell<X>, cs, j)), True{},
        Equal.cong(Maybe<&2, Co.Cell<X>>, Bool, z => Maybe.is_some(&2, Co.Cell<X>, z), Tn.Tree.nat.get(~Co.Cell<X>, Tn.Tree.nat.add(~Co.Cell<X>, cs, k, c), j), Tn.Tree.nat.get(~Co.Cell<X>, cs, j), Tp.get.other(~Co.Cell<X>, cs, k, j, c, eb)),
        Tg.one.got(~Raw.Raw.Slot<X>, ss, Co.Cover(~X, cs), j, v,
          Equal.trans(Maybe<&2, Raw.Raw.Slot<X>>, Tn.Tree.nat.get(~Raw.Raw.Slot<X>, ss, j), Tn.Tree.nat.get(~Raw.Raw.Slot<X>, edit(~Raw.Raw.Slot<X>, ss, k, es), j), Some{v},
            Equal.sym(Maybe<&2, Raw.Raw.Slot<X>>, Tn.Tree.nat.get(~Raw.Raw.Slot<X>, edit(~Raw.Raw.Slot<X>, ss, k, es), j), Tn.Tree.nat.get(~Raw.Raw.Slot<X>, ss, j), edit.other(~Raw.Raw.Slot<X>, ss, k, es, j, eb)), e), old))

def lid.each(~X: Data, +c: Know<Lid<X>, t => Lid.Old(~X, t)>, +j: Nat, +v: Raw.Raw.Slot<X>, e: {Tn.Tree.nat.get(~Raw.Raw.Slot<X>, Lid.tree(~X, c), j) == Some{v} : Maybe<&2, Raw.Raw.Slot<X>>}) -> Lid.Ok(~X, c, j, v):
  match c:
    case Know{Lid{+cs, +ss, +k, +c, +es}, +old}: lid.at(~X, Nat.is_eq(k, j), cs, ss, k, c, es, j, v, {==}, e, old)

def lid.here(~X: Data, x: Maybe<&2, Raw.Raw.Slot<X>>, +i: Nat, +c: Know<Lid<X>, t => Lid.Old(~X, t)>, at: {Tn.Tree.nat.get(~Raw.Raw.Slot<X>, Lid.tree(~X, c), i) == x : Maybe<&2, Raw.Raw.Slot<X>>}) -> Ta.Holds(Raw.Raw.Slot<X>, x, v => Lid.Ok(~X, c, i, v)):
  match x:
    case None{}: Unit{}
    case Some{+v}: (lid.each(~X, c, i, v, at), Unit{})

def lid.go(~X: Data, t: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +c: Know<Lid<X>, t => Lid.Old(~X, t)>, +cs: List<&2, Bool>, +e: {Tg.part(~Raw.Raw.Slot<X>, Lid.tree(~X, c), cs) == t : Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>}) -> Ta.All(Raw.Raw.Slot<X>, t, k => v => Lid.Ok(~X, c, Tg.climb(cs, k), v)):
  match t:
    case Tr.Tree.none{}: Unit{}
    case Tr.Tree.node{+x, +l, +r}:
      (lid.here(~X, x, Tg.climb(cs, 0n), c, Equal.trans(Maybe<&2, Raw.Raw.Slot<X>>, Tn.Tree.nat.get(~Raw.Raw.Slot<X>, Lid.tree(~X, c), Tg.climb(cs, 0n)), Tn.Tree.nat.get(~Raw.Raw.Slot<X>, Tg.part(~Raw.Raw.Slot<X>, Lid.tree(~X, c), cs), 0n), x, Tg.get.part(~Raw.Raw.Slot<X>, Lid.tree(~X, c), cs, 0n),
          Equal.cong(Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, Maybe<&2, Raw.Raw.Slot<X>>, z => Tn.Tree.nat.get(~Raw.Raw.Slot<X>, z, 0n), Tg.part(~Raw.Raw.Slot<X>, Lid.tree(~X, c), cs), Tr.Tree.node{x, l, r}, e))),
        (lid.go(~X, l, c, Con{False{}, cs}, Equal.cong(Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, z => Tg.side(~Raw.Raw.Slot<X>, False{}, z), Tg.part(~Raw.Raw.Slot<X>, Lid.tree(~X, c), cs), Tr.Tree.node{x, l, r}, e)),
          lid.go(~X, r, c, Con{True{}, cs}, Equal.cong(Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, z => Tg.side(~Raw.Raw.Slot<X>, True{}, z), Tg.part(~Raw.Raw.Slot<X>, Lid.tree(~X, c), cs), Tr.Tree.node{x, l, r}, e))))

def lid.of(~X: Data, +c: Know<Lid<X>, t => Lid.Old(~X, t)>) -> Ta.All(Raw.Raw.Slot<X>, Lid.tree(~X, c), k => v => Lid.Ok(~X, c, k, v)):
  lid.go(~X, Lid.tree(~X, c), c, Nil{}, {==})

# LAW: the raw host still has no slot that the tables do not have
def lid.all(~X: Data, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +k: Nat, +c: Co.Cell<X>, +es: Edit<Raw.Raw.Slot<X>>, old: Ta.All(Raw.Raw.Slot<X>, ss, Co.Cover(~X, cs))) ->
  Ta.All(Raw.Raw.Slot<X>, edit(~Raw.Raw.Slot<X>, ss, k, es), Co.Cover(~X, Tn.Tree.nat.add(~Co.Cell<X>, cs, k, c))):
  lid.of(~X, Know{Lid{cs, ss, k, c, es}, old})
