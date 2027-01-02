# selection: the lists of good values
# ===================================
#
# A good list of fields, or of held values, is nil or a value and a good list. No other value is
# one, so a proof about such a list has two cases.

import Base
import ../../Native/impl.bend as Nt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/arr_hold.bend as Ah
import ../../Flow/impl.bend as Fl
import ../../../Shared/proofs/kit.bend as K
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./terms.bend as Te

def list.tree(vs: Fl.Val, u: Fl.Val, m: List<&2, Nt.Wd>, new: List<&2, Gc.Spot>, old: List<&2, Gc.Spot>, a: Nat) -> Data:
  Ah.Holds.list(Re.Val.tree(Fl.Val.snoc(vs, u), True{}), m, new, old, a)

def Fields(vs: Fl.Val) -> Data:
  K.Yes(Re.is_good.fields(vs))

def Held(vs: Fl.Val) -> Data:
  K.Yes(Re.is_good.held(vs))

def field.term(+a: Fl.Val, +b: Fl.Val, good: Fields(Fl.Val.con{a, b})) -> K.Yes(Fl.Val.is_term(a)):
  K.and.l(Fl.Val.is_term(a), Re.is_good.value(a), K.and.l(Fl.Val.is_term(a) && Re.is_good.value(a), Re.is_good.fields(b), good))

def field.good(+a: Fl.Val, +b: Fl.Val, good: Fields(Fl.Val.con{a, b})) -> K.Yes(Re.is_good.value(a)):
  K.and.r(Fl.Val.is_term(a), Re.is_good.value(a), K.and.l(Fl.Val.is_term(a) && Re.is_good.value(a), Re.is_good.fields(b), good))

def field.rest(+a: Fl.Val, +b: Fl.Val, good: Fields(Fl.Val.con{a, b})) -> Fields(b):
  K.and.r(Fl.Val.is_term(a) && Re.is_good.value(a), Re.is_good.fields(b), good)

def held.good(+a: Fl.Val, +b: Fl.Val, good: Held(Fl.Val.con{a, b})) -> K.Yes(Re.is_good.value(a)):
  K.and.l(Re.is_good.value(a), Re.is_good.held(b), good)

def held.rest(+a: Fl.Val, +b: Fl.Val, good: Held(Fl.Val.con{a, b})) -> Held(b):
  K.and.r(Re.is_good.value(a), Re.is_good.held(b), good)

# the fields of a constructor are values that a code can hold
def held.of(vs: Fl.Val, +good: Fields(vs)) -> Held(vs):
  match vs:
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+a, +b}:
      K.and.i(Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.held{}), field.good(a, b, good), held.of(b, field.rest(a, b, good)))
    case Fl.Val.lab{_}:
      K.ff(Held(vs), good)
    case Fl.Val.rfl{}:
      K.ff(Held(vs), good)
    case Fl.Val.opq{}:
      K.ff(Held(vs), good)
    case Fl.Val.tup{_, _, _}:
      K.ff(Held(vs), good)
    case Fl.Val.ctor{_, _}:
      K.ff(Held(vs), good)
    case Fl.Val.nat{_}:
      K.ff(Held(vs), good)
    case Fl.Val.u32{_}:
      K.ff(Held(vs), good)
    case Fl.Val.word{_, _}:
      K.ff(Held(vs), good)
    case Fl.Val.odd{_}:
      K.ff(Held(vs), good)
    case Fl.Val.fun{_, _}:
      K.ff(Held(vs), good)
    case Fl.Val.exp{_, _}:
      K.ff(Held(vs), good)
# FACT: the two cases
def held.cases(-P: Fl.Val -> Type, nil: P(Fl.Val.nil{}), con: @+a: Fl.Val -> @+b: Fl.Val -> @+h: Held(Fl.Val.con{a, b}) -> P(Fl.Val.con{a, b}), vs: Fl.Val, +good: Held(vs)) -> P(vs):
  match vs:
    case Fl.Val.nil{}:
      nil
    case Fl.Val.con{+a, +b}:
      con(a, b, good)
    case Fl.Val.lab{_}:
      K.ff(P(vs), good)
    case Fl.Val.rfl{}:
      K.ff(P(vs), good)
    case Fl.Val.opq{}:
      K.ff(P(vs), good)
    case Fl.Val.tup{_, _, _}:
      K.ff(P(vs), good)
    case Fl.Val.ctor{_, _}:
      K.ff(P(vs), good)
    case Fl.Val.nat{_}:
      K.ff(P(vs), good)
    case Fl.Val.u32{_}:
      K.ff(P(vs), good)
    case Fl.Val.word{_, _}:
      K.ff(P(vs), good)
    case Fl.Val.odd{_}:
      K.ff(P(vs), good)
    case Fl.Val.fun{_, _}:
      K.ff(P(vs), good)
    case Fl.Val.exp{_, _}:
      K.ff(P(vs), good)
def cases(-P: Fl.Val -> Type, nil: P(Fl.Val.nil{}), con: @+a: Fl.Val -> @+b: Fl.Val -> @+h: Fields(Fl.Val.con{a, b}) -> P(Fl.Val.con{a, b}), vs: Fl.Val, +good: Fields(vs)) -> P(vs):
  match vs:
    case Fl.Val.nil{}:
      nil
    case Fl.Val.con{+a, +b}:
      con(a, b, good)
    case Fl.Val.lab{_}:
      K.ff(P(vs), good)
    case Fl.Val.rfl{}:
      K.ff(P(vs), good)
    case Fl.Val.opq{}:
      K.ff(P(vs), good)
    case Fl.Val.tup{_, _, _}:
      K.ff(P(vs), good)
    case Fl.Val.ctor{_, _}:
      K.ff(P(vs), good)
    case Fl.Val.nat{_}:
      K.ff(P(vs), good)
    case Fl.Val.u32{_}:
      K.ff(P(vs), good)
    case Fl.Val.word{_, _}:
      K.ff(P(vs), good)
    case Fl.Val.odd{_}:
      K.ff(P(vs), good)
    case Fl.Val.fun{_, _}:
      K.ff(P(vs), good)
    case Fl.Val.exp{_, _}:
      K.ff(P(vs), good)
# LAW: what holds of nil, and of a value and a list when it holds of the list, holds of each good list
def held(~P: Fl.Val -> Type, ~nil: P(Fl.Val.nil{}), ~con: @+a: Fl.Val -> @+b: Fl.Val -> @+h: Held(Fl.Val.con{a, b}) -> P(b) -> P(Fl.Val.con{a, b}), vs: Fl.Val, +good: Held(vs)) -> P(vs):
  match vs:
    case Fl.Val.nil{}:
      nil
    case Fl.Val.con{+a, +b}:
      con(a, b, good, held(~P, ~nil, ~con, b, held.rest(a, b, good)))
    case Fl.Val.lab{_}:
      K.ff(P(vs), good)
    case Fl.Val.rfl{}:
      K.ff(P(vs), good)
    case Fl.Val.opq{}:
      K.ff(P(vs), good)
    case Fl.Val.tup{_, _, _}:
      K.ff(P(vs), good)
    case Fl.Val.ctor{_, _}:
      K.ff(P(vs), good)
    case Fl.Val.nat{_}:
      K.ff(P(vs), good)
    case Fl.Val.u32{_}:
      K.ff(P(vs), good)
    case Fl.Val.word{_, _}:
      K.ff(P(vs), good)
    case Fl.Val.odd{_}:
      K.ff(P(vs), good)
    case Fl.Val.fun{_, _}:
      K.ff(P(vs), good)
    case Fl.Val.exp{_, _}:
      K.ff(P(vs), good)
def fields(~P: Fl.Val -> Type, ~nil: P(Fl.Val.nil{}), ~con: @+a: Fl.Val -> @+b: Fl.Val -> @+h: Fields(Fl.Val.con{a, b}) -> P(b) -> P(Fl.Val.con{a, b}), vs: Fl.Val, +good: Fields(vs)) -> P(vs):
  match vs:
    case Fl.Val.nil{}:
      nil
    case Fl.Val.con{+a, +b}:
      con(a, b, good, fields(~P, ~nil, ~con, b, field.rest(a, b, good)))
    case Fl.Val.lab{_}:
      K.ff(P(vs), good)
    case Fl.Val.rfl{}:
      K.ff(P(vs), good)
    case Fl.Val.opq{}:
      K.ff(P(vs), good)
    case Fl.Val.tup{_, _, _}:
      K.ff(P(vs), good)
    case Fl.Val.ctor{_, _}:
      K.ff(P(vs), good)
    case Fl.Val.nat{_}:
      K.ff(P(vs), good)
    case Fl.Val.u32{_}:
      K.ff(P(vs), good)
    case Fl.Val.word{_, _}:
      K.ff(P(vs), good)
    case Fl.Val.odd{_}:
      K.ff(P(vs), good)
    case Fl.Val.fun{_, _}:
      K.ff(P(vs), good)
    case Fl.Val.exp{_, _}:
      K.ff(P(vs), good)
def tree.count(vs: Fl.Val, +good: Fields(vs)) -> {Re.count.tree(vs) == Fl.Val.length(vs) : Nat}:
  fields(~(vs => {Re.count.tree(vs) == Fl.Val.length(vs) : Nat}), ~{==}, ~(a => b => _ => ih => (%ih : {1n+Re.count.tree(b) == 1n+_ : Nat}; {==})), vs, good)

def append.nil(vs: Fl.Val, +good: Held(vs)) -> {Fl.Val.append(vs, Fl.Val.nil{}) == vs : Fl.Val}:
  held(~(vs => {Fl.Val.append(vs, Fl.Val.nil{}) == vs : Fl.Val}), ~{==}, ~(a => b => _ => e => Equal.cong(Fl.Val, Fl.Val, l => Fl.Val.con{a, l}, Fl.Val.append(b, Fl.Val.nil{}), b, e)), vs, good)

# A value more at the end
# -----------------------

def snoc.good(vs: Fl.Val, +u: Fl.Val, +good: Fields(vs), +one: Fields(Fl.Val.con{u, Fl.Val.nil{}})) -> Fields(Fl.Val.snoc(vs, u)):
  match vs:
    case Fl.Val.nil{}:
      one
    case Fl.Val.con{+a, +b}:
      K.and.i(Fl.Val.is_term(a) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(Fl.Val.snoc(b, u), Re.Place.fields{}), K.and.l(Fl.Val.is_term(a) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.fields{}), good), snoc.good(b, u, field.rest(a, b, good), one))
    case Fl.Val.lab{_}:
      K.ff(Fields(Fl.Val.snoc(vs, u)), good)
    case Fl.Val.rfl{}:
      K.ff(Fields(Fl.Val.snoc(vs, u)), good)
    case Fl.Val.opq{}:
      K.ff(Fields(Fl.Val.snoc(vs, u)), good)
    case Fl.Val.tup{_, _, _}:
      K.ff(Fields(Fl.Val.snoc(vs, u)), good)
    case Fl.Val.ctor{_, _}:
      K.ff(Fields(Fl.Val.snoc(vs, u)), good)
    case Fl.Val.nat{_}:
      K.ff(Fields(Fl.Val.snoc(vs, u)), good)
    case Fl.Val.u32{_}:
      K.ff(Fields(Fl.Val.snoc(vs, u)), good)
    case Fl.Val.word{_, _}:
      K.ff(Fields(Fl.Val.snoc(vs, u)), good)
    case Fl.Val.odd{_}:
      K.ff(Fields(Fl.Val.snoc(vs, u)), good)
    case Fl.Val.fun{_, _}:
      K.ff(Fields(Fl.Val.snoc(vs, u)), good)
    case Fl.Val.exp{_, _}:
      K.ff(Fields(Fl.Val.snoc(vs, u)), good)


def and.next(d: Bool, x: Bool, +y: Bool, +z: Bool, e: {x == Bool.and(y, z) : Bool}) -> {Bool.and(d, x) == Bool.and(Bool.and(d, y), z) : Bool}:
  match d:
    case True{}:
      e
    case False{}:
      {==}

def snoc.data(vs: Fl.Val, +u: Fl.Val, +good: Fields(vs)) -> {Te.go.snoc(vs, u) == Bool.and(Fl.Val.is_data.go(vs, True{}), Fl.Val.is_data(u)) : Bool}:
  fields(~(vs => @+u: Fl.Val -> {Te.go.snoc(vs, u) == Bool.and(Fl.Val.is_data.go(vs, True{}), Fl.Val.is_data(u)) : Bool}), ~(u => K.and.t(Fl.Val.is_data(u))),
    ~(a => +b => _ => ih => +u => and.next(Fl.Val.is_data(a), Te.go.snoc(b, u), Fl.Val.is_data.go(b, True{}), Fl.Val.is_data(u), {ih : @+u: Fl.Val -> {Te.go.snoc(b, u) == Bool.and(Fl.Val.is_data.go(b, True{}), Fl.Val.is_data(u)) : Bool}}(u))), vs, good)(u)

# the trees of the values of a list stand one after the other
def list.snoc(vs: Fl.Val, +u: Fl.Val, +m: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +a: Nat, +good: Fields(vs), hl: Ah.Holds.list(Re.Val.tree(vs, True{}), m, new, old, a),
  hv: Ah.Holds(Re.Tree.of(u), m, new, old, Nt.Mem.get(m, Nat.add(Fl.Val.length(vs), a)))) -> list.tree(vs, u, m, new, old, a):
  match vs hl:
    case Fl.Val.nil{} _:
      (hv, Unit{})
    case Fl.Val.con{+c, +b} Tuple{one, more}:
      (one, list.snoc(b, u, m, new, old, 1n+a, field.rest(c, b, good), more, (%Equal.sym(Nat, Nat.add(Fl.Val.length(b), 1n+a), 1n+Nat.add(Fl.Val.length(b), a), K.add.succ(Fl.Val.length(b), a)) : Ah.Holds(Re.Tree.of(u), m, new, old, Nt.Mem.get(m, _)); hv)))
    case Fl.Val.lab{_} _:
      K.ff(list.tree(vs, u, m, new, old, a), good)
    case Fl.Val.rfl{} _:
      K.ff(list.tree(vs, u, m, new, old, a), good)
    case Fl.Val.opq{} _:
      K.ff(list.tree(vs, u, m, new, old, a), good)
    case Fl.Val.tup{_, _, _} _:
      K.ff(list.tree(vs, u, m, new, old, a), good)
    case Fl.Val.ctor{_, _} _:
      K.ff(list.tree(vs, u, m, new, old, a), good)
    case Fl.Val.nat{_} _:
      K.ff(list.tree(vs, u, m, new, old, a), good)
    case Fl.Val.u32{_} _:
      K.ff(list.tree(vs, u, m, new, old, a), good)
    case Fl.Val.word{_, _} _:
      K.ff(list.tree(vs, u, m, new, old, a), good)
    case Fl.Val.odd{_} _:
      K.ff(list.tree(vs, u, m, new, old, a), good)
    case Fl.Val.fun{_, _} _:
      K.ff(list.tree(vs, u, m, new, old, a), good)
    case Fl.Val.exp{_, _} _:
      K.ff(list.tree(vs, u, m, new, old, a), good)

