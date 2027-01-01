# The own variables of a lane that a turn with the cells reads
# ============================================================
#
# For ./lanes_follow_bulk.bend. N.Bulk says four of the own variables of the lane: On, Rel, Goes and Again. The model takes Mk.Owns. LEMMA owns: behind the end of both lists zeros, the two are the same for the mask of ../../Machine/proofs/lane_mark_same.bend.
# This file is made, one step for each variable up to Again

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/turn_same.bend as Ts
import ../../Machine/proofs/lane_mark_same.bend as Lm
import ../../Machine/proofs/host/mark.bend as Mk
import ./lanes_now.bend as N

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Cat(+xs: Vs(), +ys: Vs()) -> Vs():
  List.append(&2, U32, xs, ys)

def Len(+xs: Vs()) -> Nat:
  List.length(&2, U32, xs)

# Mk.Owns, where the links start at rel
def Owns(+rel: U32) -> Vs():
  Me.With(U32, Me.With(U32, Mk.Zeros(60n), G.Rel(), Ma.Vars.count(), rel), G.On(), Ma.Vars.count(), 1)

def Goal(+rel: U32, +xs: Vs()) -> Data:
  {Ts.Only(Cat(xs, Mk.Zeros(60n)), Lm.Own()) == Ts.Only(Cat(Owns(rel), Mk.Zeros(Len(xs))), Lm.Own()) : Vs()}

def Has(+rel: U32, +xs: Vs()) -> Data:
  K.P2(N.More.has(xs, G.On(), 1), K.P2(N.More.has(xs, G.Rel(), rel), K.P2(N.More.has(xs, G.Goes(), 0), N.More.has(xs, G.Again(), 0))))

def only.none(ys: Vs()) -> {Ts.Only(ys, Nil{}) == Mk.Zeros(List.length(&2, U32, ys)) : Vs()}:
  match ys:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Vs(), Vs(), l => Con{0, l}, Ts.Only(rest, Nil{}), Mk.Zeros(Len(rest)), only.none(rest))

def only.three(ys: Vs()) -> {Ts.Only(ys, [False{}, False{}, False{}]) == Ts.Only(ys, Nil{}) : Vs()}:
  match ys:
    case Nil{}:
      {==}
    case Con{_, Nil{}}:
      {==}
    case Con{_, Con{_, Nil{}}}:
      {==}
    case Con{_, Con{_, Con{_, _}}}:
      {==}

def len.zeros(n: Nat) -> {Len(Mk.Zeros(n)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      Equal.cong(Nat, Nat, k => 1n+k, Len(Mk.Zeros(p)), p, len.zeros(p))

def len.pad(r: Vs(), +n: Nat) -> {Len(Cat(r, Mk.Zeros(n))) == Nat.add(Len(r), n) : Nat}:
  match r:
    case Nil{}:
      len.zeros(n)
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, k => 1n+k, Len(Cat(rest, Mk.Zeros(n))), Nat.add(Len(rest), n), len.pad(rest, n))

def none(+ys: Vs()) -> {Ts.Only(ys, [False{}, False{}, False{}]) == Mk.Zeros(Len(ys)) : Vs()}:
  Equal.trans(Vs(), Ts.Only(ys, [False{}, False{}, False{}]), Ts.Only(ys, Nil{}), Mk.Zeros(Len(ys)), only.three(ys), only.none(ys))

# the rest of both lists
def rest(+r: Vs()) -> {Ts.Only(Cat(r, Mk.Zeros(60n)), [False{}, False{}, False{}]) == Ts.Only(Cat(Mk.Zeros(3n), Mk.Zeros(Nat.add(57n, Len(r)))), [False{}, False{}, False{}]) : Vs()}:
  +z = {Nat.add(60n, Len(r)) : Nat}
  K.trans3(Vs(), Ts.Only(Cat(r, Mk.Zeros(60n)), [False{}, False{}, False{}]), Mk.Zeros(Len(Cat(r, Mk.Zeros(60n)))), Mk.Zeros(z), Ts.Only(Mk.Zeros(z), [False{}, False{}, False{}]), none(Cat(r, Mk.Zeros(60n))),
    Equal.cong(Nat, Vs(), k => Mk.Zeros(k), Len(Cat(r, Mk.Zeros(60n))), z, Equal.trans(Nat, Len(Cat(r, Mk.Zeros(60n))), Nat.add(Len(r), 60n), z, len.pad(r, 60n), K.add.comm(Len(r), 60n))),
    Equal.sym(Vs(), Ts.Only(Mk.Zeros(z), [False{}, False{}, False{}]), Mk.Zeros(z), Equal.trans(Vs(), Ts.Only(Mk.Zeros(z), [False{}, False{}, False{}]), Mk.Zeros(Len(Mk.Zeros(z))), Mk.Zeros(z), none(Mk.Zeros(z)), Equal.cong(Nat, Vs(), k => Mk.Zeros(k), Len(Mk.Zeros(z)), z, len.zeros(z)))))

def no(+rel: U32, +xs: Vs(), +e: {Me.At(U32, xs, G.Again(), Ma.Vars.count()) == None{} : Mu()}, h: Has(rel, xs)) -> Goal(rel, xs):
  (_, h1) = h
  (_, h2) = h1
  (_, d) = h2
  K.none.some(U32, Goal(rel, xs), 0, Equal.trans(Mu(), None{}, Me.At(U32, xs, G.Again(), Ma.Vars.count()), Some{0}, Equal.sym(Mu(), Me.At(U32, xs, G.Again(), Ma.Vars.count()), None{}, e), d))

def last(+rel: U32, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, +x16: U32, +x17: U32, +x18: U32, +x19: U32, +x20: U32, +x21: U32, +x22: U32, +x23: U32, +x24: U32, +x25: U32, +x26: U32, +x27: U32, +x28: U32, +x29: U32, +x30: U32, +x31: U32, +x32: U32, +x33: U32, +x34: U32, +x35: U32, +x36: U32, +x37: U32, +x38: U32, +x39: U32, +x40: U32, +x41: U32, +x42: U32, +x43: U32, +x44: U32, +x45: U32, +x46: U32, +x47: U32, +x48: U32, +x49: U32, +x50: U32, +x51: U32, +x52: U32, +x53: U32, +x54: U32, +x55: U32, +x56: U32, +r: Vs(), +a: {x37 == 1 : U32}, +b: {x5 == rel : U32}, +c: {x31 == 0 : U32}, +d: {x56 == 0 : U32}) -> Goal(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Con{x34, Con{x35, Con{x36, Con{x37, Con{x38, Con{x39, Con{x40, Con{x41, Con{x42, Con{x43, Con{x44, Con{x45, Con{x46, Con{x47, Con{x48, Con{x49, Con{x50, Con{x51, Con{x52, Con{x53, Con{x54, Con{x55, Con{x56, r}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}):
  %Equal.sym(U32, x37, 1, a) : {Con{0, Con{0, Con{0, Con{0, Con{0, Con{x5, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{x31, Con{0, Con{0, Con{0, Con{0, Con{0, Con{_, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{x56, Ts.Only(Cat(r, Mk.Zeros(60n)), [False{}, False{}, False{}])}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} == Con{0, Con{0, Con{0, Con{0, Con{0, Con{rel, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{1, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Ts.Only(Cat(Mk.Zeros(3n), Mk.Zeros(Nat.add(57n, Len(r)))), [False{}, False{}, False{}])}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} : Vs()}
  %Equal.sym(U32, x5, rel, b) : {Con{0, Con{0, Con{0, Con{0, Con{0, Con{_, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{x31, Con{0, Con{0, Con{0, Con{0, Con{0, Con{1, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{x56, Ts.Only(Cat(r, Mk.Zeros(60n)), [False{}, False{}, False{}])}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} == Con{0, Con{0, Con{0, Con{0, Con{0, Con{rel, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{1, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Ts.Only(Cat(Mk.Zeros(3n), Mk.Zeros(Nat.add(57n, Len(r)))), [False{}, False{}, False{}])}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} : Vs()}
  %Equal.sym(U32, x31, 0, c) : {Con{0, Con{0, Con{0, Con{0, Con{0, Con{rel, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{_, Con{0, Con{0, Con{0, Con{0, Con{0, Con{1, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{x56, Ts.Only(Cat(r, Mk.Zeros(60n)), [False{}, False{}, False{}])}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} == Con{0, Con{0, Con{0, Con{0, Con{0, Con{rel, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{1, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Ts.Only(Cat(Mk.Zeros(3n), Mk.Zeros(Nat.add(57n, Len(r)))), [False{}, False{}, False{}])}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} : Vs()}
  %Equal.sym(U32, x56, 0, d) : {Con{0, Con{0, Con{0, Con{0, Con{0, Con{rel, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{1, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{_, Ts.Only(Cat(r, Mk.Zeros(60n)), [False{}, False{}, False{}])}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} == Con{0, Con{0, Con{0, Con{0, Con{0, Con{rel, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{1, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Ts.Only(Cat(Mk.Zeros(3n), Mk.Zeros(Nat.add(57n, Len(r)))), [False{}, False{}, False{}])}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} : Vs()}
  %rest(r) : {Con{0, Con{0, Con{0, Con{0, Con{0, Con{rel, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{1, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Ts.Only(Cat(r, Mk.Zeros(60n)), [False{}, False{}, False{}])}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} == Con{0, Con{0, Con{0, Con{0, Con{0, Con{rel, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{1, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, Con{0, _}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} : Vs()}
  {==}

def step57(+rel: U32, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, +x16: U32, +x17: U32, +x18: U32, +x19: U32, +x20: U32, +x21: U32, +x22: U32, +x23: U32, +x24: U32, +x25: U32, +x26: U32, +x27: U32, +x28: U32, +x29: U32, +x30: U32, +x31: U32, +x32: U32, +x33: U32, +x34: U32, +x35: U32, +x36: U32, +x37: U32, +x38: U32, +x39: U32, +x40: U32, +x41: U32, +x42: U32, +x43: U32, +x44: U32, +x45: U32, +x46: U32, +x47: U32, +x48: U32, +x49: U32, +x50: U32, +x51: U32, +x52: U32, +x53: U32, +x54: U32, +x55: U32, +x56: U32, +r: Vs(), h: Has(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Con{x34, Con{x35, Con{x36, Con{x37, Con{x38, Con{x39, Con{x40, Con{x41, Con{x42, Con{x43, Con{x44, Con{x45, Con{x46, Con{x47, Con{x48, Con{x49, Con{x50, Con{x51, Con{x52, Con{x53, Con{x54, Con{x55, Con{x56, r}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}})) -> Goal(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Con{x34, Con{x35, Con{x36, Con{x37, Con{x38, Con{x39, Con{x40, Con{x41, Con{x42, Con{x43, Con{x44, Con{x45, Con{x46, Con{x47, Con{x48, Con{x49, Con{x50, Con{x51, Con{x52, Con{x53, Con{x54, Con{x55, Con{x56, r}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}):
  (a, h1) = h
  (b, h2) = h1
  (c, d) = h2
  last(rel, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, r, K.some.inj(U32, x37, 1, a), K.some.inj(U32, x5, rel, b), K.some.inj(U32, x31, 0, c), K.some.inj(U32, x56, 0, d))

def step56(+rel: U32, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, +x16: U32, +x17: U32, +x18: U32, +x19: U32, +x20: U32, +x21: U32, +x22: U32, +x23: U32, +x24: U32, +x25: U32, +x26: U32, +x27: U32, +x28: U32, +x29: U32, +x30: U32, +x31: U32, +x32: U32, +x33: U32, +x34: U32, +x35: U32, +x36: U32, +x37: U32, +x38: U32, +x39: U32, +x40: U32, +x41: U32, +x42: U32, +x43: U32, +x44: U32, +x45: U32, +x46: U32, +x47: U32, +x48: U32, +x49: U32, +x50: U32, +x51: U32, +x52: U32, +x53: U32, +x54: U32, +x55: U32, r: Vs(), h: Has(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Con{x34, Con{x35, Con{x36, Con{x37, Con{x38, Con{x39, Con{x40, Con{x41, Con{x42, Con{x43, Con{x44, Con{x45, Con{x46, Con{x47, Con{x48, Con{x49, Con{x50, Con{x51, Con{x52, Con{x53, Con{x54, Con{x55, r}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}})) -> Goal(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Con{x34, Con{x35, Con{x36, Con{x37, Con{x38, Con{x39, Con{x40, Con{x41, Con{x42, Con{x43, Con{x44, Con{x45, Con{x46, Con{x47, Con{x48, Con{x49, Con{x50, Con{x51, Con{x52, Con{x53, Con{x54, Con{x55, r}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}):
  match r h:
    case Nil{} h:
      no(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Con{x34, Con{x35, Con{x36, Con{x37, Con{x38, Con{x39, Con{x40, Con{x41, Con{x42, Con{x43, Con{x44, Con{x45, Con{x46, Con{x47, Con{x48, Con{x49, Con{x50, Con{x51, Con{x52, Con{x53, Con{x54, Con{x55, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, {==}, h)
    case Con{+x, +t} h:
      step57(rel, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x, t, h)

def step55(+rel: U32, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, +x16: U32, +x17: U32, +x18: U32, +x19: U32, +x20: U32, +x21: U32, +x22: U32, +x23: U32, +x24: U32, +x25: U32, +x26: U32, +x27: U32, +x28: U32, +x29: U32, +x30: U32, +x31: U32, +x32: U32, +x33: U32, +x34: U32, +x35: U32, +x36: U32, +x37: U32, +x38: U32, +x39: U32, +x40: U32, +x41: U32, +x42: U32, +x43: U32, +x44: U32, +x45: U32, +x46: U32, +x47: U32, +x48: U32, +x49: U32, +x50: U32, +x51: U32, +x52: U32, +x53: U32, +x54: U32, r: Vs(), h: Has(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Con{x34, Con{x35, Con{x36, Con{x37, Con{x38, Con{x39, Con{x40, Con{x41, Con{x42, Con{x43, Con{x44, Con{x45, Con{x46, Con{x47, Con{x48, Con{x49, Con{x50, Con{x51, Con{x52, Con{x53, Con{x54, r}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}})) -> Goal(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Con{x34, Con{x35, Con{x36, Con{x37, Con{x38, Con{x39, Con{x40, Con{x41, Con{x42, Con{x43, Con{x44, Con{x45, Con{x46, Con{x47, Con{x48, Con{x49, Con{x50, Con{x51, Con{x52, Con{x53, Con{x54, r}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}):
  match r h:
    case Nil{} h:
      no(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Con{x34, Con{x35, Con{x36, Con{x37, Con{x38, Con{x39, Con{x40, Con{x41, Con{x42, Con{x43, Con{x44, Con{x45, Con{x46, Con{x47, Con{x48, Con{x49, Con{x50, Con{x51, Con{x52, Con{x53, Con{x54, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, {==}, h)
    case Con{+x, +t} h:
      step56(rel, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x, t, h)

def step54(+rel: U32, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, +x16: U32, +x17: U32, +x18: U32, +x19: U32, +x20: U32, +x21: U32, +x22: U32, +x23: U32, +x24: U32, +x25: U32, +x26: U32, +x27: U32, +x28: U32, +x29: U32, +x30: U32, +x31: U32, +x32: U32, +x33: U32, +x34: U32, +x35: U32, +x36: U32, +x37: U32, +x38: U32, +x39: U32, +x40: U32, +x41: U32, +x42: U32, +x43: U32, +x44: U32, +x45: U32, +x46: U32, +x47: U32, +x48: U32, +x49: U32, +x50: U32, +x51: U32, +x52: U32, +x53: U32, r: Vs(), h: Has(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Con{x34, Con{x35, Con{x36, Con{x37, Con{x38, Con{x39, Con{x40, Con{x41, Con{x42, Con{x43, Con{x44, Con{x45, Con{x46, Con{x47, Con{x48, Con{x49, Con{x50, Con{x51, Con{x52, Con{x53, r}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}})) -> Goal(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Con{x34, Con{x35, Con{x36, Con{x37, Con{x38, Con{x39, Con{x40, Con{x41, Con{x42, Con{x43, Con{x44, Con{x45, Con{x46, Con{x47, Con{x48, Con{x49, Con{x50, Con{x51, Con{x52, Con{x53, r}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}):
  match r h:
    case Nil{} h:
      no(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Con{x34, Con{x35, Con{x36, Con{x37, Con{x38, Con{x39, Con{x40, Con{x41, Con{x42, Con{x43, Con{x44, Con{x45, Con{x46, Con{x47, Con{x48, Con{x49, Con{x50, Con{x51, Con{x52, Con{x53, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, {==}, h)
    case Con{+x, +t} h:
      step55(rel, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x, t, h)

def step53(+rel: U32, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, +x16: U32, +x17: U32, +x18: U32, +x19: U32, +x20: U32, +x21: U32, +x22: U32, +x23: U32, +x24: U32, +x25: U32, +x26: U32, +x27: U32, +x28: U32, +x29: U32, +x30: U32, +x31: U32, +x32: U32, +x33: U32, +x34: U32, +x35: U32, +x36: U32, +x37: U32, +x38: U32, +x39: U32, +x40: U32, +x41: U32, +x42: U32, +x43: U32, +x44: U32, +x45: U32, +x46: U32, +x47: U32, +x48: U32, +x49: U32, +x50: U32, +x51: U32, +x52: U32, r: Vs(), h: Has(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Con{x34, Con{x35, Con{x36, Con{x37, Con{x38, Con{x39, Con{x40, Con{x41, Con{x42, Con{x43, Con{x44, Con{x45, Con{x46, Con{x47, Con{x48, Con{x49, Con{x50, Con{x51, Con{x52, r}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}})) -> Goal(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Con{x34, Con{x35, Con{x36, Con{x37, Con{x38, Con{x39, Con{x40, Con{x41, Con{x42, Con{x43, Con{x44, Con{x45, Con{x46, Con{x47, Con{x48, Con{x49, Con{x50, Con{x51, Con{x52, r}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}):
  match r h:
    case Nil{} h:
      no(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Con{x34, Con{x35, Con{x36, Con{x37, Con{x38, Con{x39, Con{x40, Con{x41, Con{x42, Con{x43, Con{x44, Con{x45, Con{x46, Con{x47, Con{x48, Con{x49, Con{x50, Con{x51, Con{x52, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, {==}, h)
    case Con{+x, +t} h:
      step54(rel, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x, t, h)

def step52(+rel: U32, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, +x16: U32, +x17: U32, +x18: U32, +x19: U32, +x20: U32, +x21: U32, +x22: U32, +x23: U32, +x24: U32, +x25: U32, +x26: U32, +x27: U32, +x28: U32, +x29: U32, +x30: U32, +x31: U32, +x32: U32, +x33: U32, +x34: U32, +x35: U32, +x36: U32, +x37: U32, +x38: U32, +x39: U32, +x40: U32, +x41: U32, +x42: U32, +x43: U32, +x44: U32, +x45: U32, +x46: U32, +x47: U32, +x48: U32, +x49: U32, +x50: U32, +x51: U32, r: Vs(), h: Has(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Con{x34, Con{x35, Con{x36, Con{x37, Con{x38, Con{x39, Con{x40, Con{x41, Con{x42, Con{x43, Con{x44, Con{x45, Con{x46, Con{x47, Con{x48, Con{x49, Con{x50, Con{x51, r}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}})) -> Goal(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Con{x34, Con{x35, Con{x36, Con{x37, Con{x38, Con{x39, Con{x40, Con{x41, Con{x42, Con{x43, Con{x44, Con{x45, Con{x46, Con{x47, Con{x48, Con{x49, Con{x50, Con{x51, r}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}):
  match r h:
    case Nil{} h:
      no(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Con{x34, Con{x35, Con{x36, Con{x37, Con{x38, Con{x39, Con{x40, Con{x41, Con{x42, Con{x43, Con{x44, Con{x45, Con{x46, Con{x47, Con{x48, Con{x49, Con{x50, Con{x51, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, {==}, h)
    case Con{+x, +t} h:
      step53(rel, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x, t, h)

def step51(+rel: U32, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, +x16: U32, +x17: U32, +x18: U32, +x19: U32, +x20: U32, +x21: U32, +x22: U32, +x23: U32, +x24: U32, +x25: U32, +x26: U32, +x27: U32, +x28: U32, +x29: U32, +x30: U32, +x31: U32, +x32: U32, +x33: U32, +x34: U32, +x35: U32, +x36: U32, +x37: U32, +x38: U32, +x39: U32, +x40: U32, +x41: U32, +x42: U32, +x43: U32, +x44: U32, +x45: U32, +x46: U32, +x47: U32, +x48: U32, +x49: U32, +x50: U32, r: Vs(), h: Has(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Con{x34, Con{x35, Con{x36, Con{x37, Con{x38, Con{x39, Con{x40, Con{x41, Con{x42, Con{x43, Con{x44, Con{x45, Con{x46, Con{x47, Con{x48, Con{x49, Con{x50, r}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}})) -> Goal(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Con{x34, Con{x35, Con{x36, Con{x37, Con{x38, Con{x39, Con{x40, Con{x41, Con{x42, Con{x43, Con{x44, Con{x45, Con{x46, Con{x47, Con{x48, Con{x49, Con{x50, r}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}):
  match r h:
    case Nil{} h:
      no(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Con{x34, Con{x35, Con{x36, Con{x37, Con{x38, Con{x39, Con{x40, Con{x41, Con{x42, Con{x43, Con{x44, Con{x45, Con{x46, Con{x47, Con{x48, Con{x49, Con{x50, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, {==}, h)
    case Con{+x, +t} h:
      step52(rel, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x, t, h)

def step50(+rel: U32, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, +x16: U32, +x17: U32, +x18: U32, +x19: U32, +x20: U32, +x21: U32, +x22: U32, +x23: U32, +x24: U32, +x25: U32, +x26: U32, +x27: U32, +x28: U32, +x29: U32, +x30: U32, +x31: U32, +x32: U32, +x33: U32, +x34: U32, +x35: U32, +x36: U32, +x37: U32, +x38: U32, +x39: U32, +x40: U32, +x41: U32, +x42: U32, +x43: U32, +x44: U32, +x45: U32, +x46: U32, +x47: U32, +x48: U32, +x49: U32, r: Vs(), h: Has(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Con{x34, Con{x35, Con{x36, Con{x37, Con{x38, Con{x39, Con{x40, Con{x41, Con{x42, Con{x43, Con{x44, Con{x45, Con{x46, Con{x47, Con{x48, Con{x49, r}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}})) -> Goal(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Con{x34, Con{x35, Con{x36, Con{x37, Con{x38, Con{x39, Con{x40, Con{x41, Con{x42, Con{x43, Con{x44, Con{x45, Con{x46, Con{x47, Con{x48, Con{x49, r}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}):
  match r h:
    case Nil{} h:
      no(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Con{x34, Con{x35, Con{x36, Con{x37, Con{x38, Con{x39, Con{x40, Con{x41, Con{x42, Con{x43, Con{x44, Con{x45, Con{x46, Con{x47, Con{x48, Con{x49, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, {==}, h)
    case Con{+x, +t} h:
      step51(rel, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x, t, h)

def step49(+rel: U32, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, +x16: U32, +x17: U32, +x18: U32, +x19: U32, +x20: U32, +x21: U32, +x22: U32, +x23: U32, +x24: U32, +x25: U32, +x26: U32, +x27: U32, +x28: U32, +x29: U32, +x30: U32, +x31: U32, +x32: U32, +x33: U32, +x34: U32, +x35: U32, +x36: U32, +x37: U32, +x38: U32, +x39: U32, +x40: U32, +x41: U32, +x42: U32, +x43: U32, +x44: U32, +x45: U32, +x46: U32, +x47: U32, +x48: U32, r: Vs(), h: Has(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Con{x34, Con{x35, Con{x36, Con{x37, Con{x38, Con{x39, Con{x40, Con{x41, Con{x42, Con{x43, Con{x44, Con{x45, Con{x46, Con{x47, Con{x48, r}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}})) -> Goal(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Con{x34, Con{x35, Con{x36, Con{x37, Con{x38, Con{x39, Con{x40, Con{x41, Con{x42, Con{x43, Con{x44, Con{x45, Con{x46, Con{x47, Con{x48, r}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}):
  match r h:
    case Nil{} h:
      no(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Con{x34, Con{x35, Con{x36, Con{x37, Con{x38, Con{x39, Con{x40, Con{x41, Con{x42, Con{x43, Con{x44, Con{x45, Con{x46, Con{x47, Con{x48, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, {==}, h)
    case Con{+x, +t} h:
      step50(rel, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x, t, h)

def step48(+rel: U32, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, +x16: U32, +x17: U32, +x18: U32, +x19: U32, +x20: U32, +x21: U32, +x22: U32, +x23: U32, +x24: U32, +x25: U32, +x26: U32, +x27: U32, +x28: U32, +x29: U32, +x30: U32, +x31: U32, +x32: U32, +x33: U32, +x34: U32, +x35: U32, +x36: U32, +x37: U32, +x38: U32, +x39: U32, +x40: U32, +x41: U32, +x42: U32, +x43: U32, +x44: U32, +x45: U32, +x46: U32, +x47: U32, r: Vs(), h: Has(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Con{x34, Con{x35, Con{x36, Con{x37, Con{x38, Con{x39, Con{x40, Con{x41, Con{x42, Con{x43, Con{x44, Con{x45, Con{x46, Con{x47, r}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}})) -> Goal(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Con{x34, Con{x35, Con{x36, Con{x37, Con{x38, Con{x39, Con{x40, Con{x41, Con{x42, Con{x43, Con{x44, Con{x45, Con{x46, Con{x47, r}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}):
  match r h:
    case Nil{} h:
      no(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Con{x34, Con{x35, Con{x36, Con{x37, Con{x38, Con{x39, Con{x40, Con{x41, Con{x42, Con{x43, Con{x44, Con{x45, Con{x46, Con{x47, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, {==}, h)
    case Con{+x, +t} h:
      step49(rel, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x, t, h)

def step47(+rel: U32, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, +x16: U32, +x17: U32, +x18: U32, +x19: U32, +x20: U32, +x21: U32, +x22: U32, +x23: U32, +x24: U32, +x25: U32, +x26: U32, +x27: U32, +x28: U32, +x29: U32, +x30: U32, +x31: U32, +x32: U32, +x33: U32, +x34: U32, +x35: U32, +x36: U32, +x37: U32, +x38: U32, +x39: U32, +x40: U32, +x41: U32, +x42: U32, +x43: U32, +x44: U32, +x45: U32, +x46: U32, r: Vs(), h: Has(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Con{x34, Con{x35, Con{x36, Con{x37, Con{x38, Con{x39, Con{x40, Con{x41, Con{x42, Con{x43, Con{x44, Con{x45, Con{x46, r}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}})) -> Goal(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Con{x34, Con{x35, Con{x36, Con{x37, Con{x38, Con{x39, Con{x40, Con{x41, Con{x42, Con{x43, Con{x44, Con{x45, Con{x46, r}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}):
  match r h:
    case Nil{} h:
      no(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Con{x34, Con{x35, Con{x36, Con{x37, Con{x38, Con{x39, Con{x40, Con{x41, Con{x42, Con{x43, Con{x44, Con{x45, Con{x46, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, {==}, h)
    case Con{+x, +t} h:
      step48(rel, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x, t, h)

def step46(+rel: U32, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, +x16: U32, +x17: U32, +x18: U32, +x19: U32, +x20: U32, +x21: U32, +x22: U32, +x23: U32, +x24: U32, +x25: U32, +x26: U32, +x27: U32, +x28: U32, +x29: U32, +x30: U32, +x31: U32, +x32: U32, +x33: U32, +x34: U32, +x35: U32, +x36: U32, +x37: U32, +x38: U32, +x39: U32, +x40: U32, +x41: U32, +x42: U32, +x43: U32, +x44: U32, +x45: U32, r: Vs(), h: Has(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Con{x34, Con{x35, Con{x36, Con{x37, Con{x38, Con{x39, Con{x40, Con{x41, Con{x42, Con{x43, Con{x44, Con{x45, r}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}})) -> Goal(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Con{x34, Con{x35, Con{x36, Con{x37, Con{x38, Con{x39, Con{x40, Con{x41, Con{x42, Con{x43, Con{x44, Con{x45, r}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}):
  match r h:
    case Nil{} h:
      no(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Con{x34, Con{x35, Con{x36, Con{x37, Con{x38, Con{x39, Con{x40, Con{x41, Con{x42, Con{x43, Con{x44, Con{x45, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, {==}, h)
    case Con{+x, +t} h:
      step47(rel, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x, t, h)

def step45(+rel: U32, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, +x16: U32, +x17: U32, +x18: U32, +x19: U32, +x20: U32, +x21: U32, +x22: U32, +x23: U32, +x24: U32, +x25: U32, +x26: U32, +x27: U32, +x28: U32, +x29: U32, +x30: U32, +x31: U32, +x32: U32, +x33: U32, +x34: U32, +x35: U32, +x36: U32, +x37: U32, +x38: U32, +x39: U32, +x40: U32, +x41: U32, +x42: U32, +x43: U32, +x44: U32, r: Vs(), h: Has(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Con{x34, Con{x35, Con{x36, Con{x37, Con{x38, Con{x39, Con{x40, Con{x41, Con{x42, Con{x43, Con{x44, r}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}})) -> Goal(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Con{x34, Con{x35, Con{x36, Con{x37, Con{x38, Con{x39, Con{x40, Con{x41, Con{x42, Con{x43, Con{x44, r}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}):
  match r h:
    case Nil{} h:
      no(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Con{x34, Con{x35, Con{x36, Con{x37, Con{x38, Con{x39, Con{x40, Con{x41, Con{x42, Con{x43, Con{x44, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, {==}, h)
    case Con{+x, +t} h:
      step46(rel, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x, t, h)

def step44(+rel: U32, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, +x16: U32, +x17: U32, +x18: U32, +x19: U32, +x20: U32, +x21: U32, +x22: U32, +x23: U32, +x24: U32, +x25: U32, +x26: U32, +x27: U32, +x28: U32, +x29: U32, +x30: U32, +x31: U32, +x32: U32, +x33: U32, +x34: U32, +x35: U32, +x36: U32, +x37: U32, +x38: U32, +x39: U32, +x40: U32, +x41: U32, +x42: U32, +x43: U32, r: Vs(), h: Has(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Con{x34, Con{x35, Con{x36, Con{x37, Con{x38, Con{x39, Con{x40, Con{x41, Con{x42, Con{x43, r}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}})) -> Goal(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Con{x34, Con{x35, Con{x36, Con{x37, Con{x38, Con{x39, Con{x40, Con{x41, Con{x42, Con{x43, r}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}):
  match r h:
    case Nil{} h:
      no(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Con{x34, Con{x35, Con{x36, Con{x37, Con{x38, Con{x39, Con{x40, Con{x41, Con{x42, Con{x43, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, {==}, h)
    case Con{+x, +t} h:
      step45(rel, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x, t, h)

def step43(+rel: U32, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, +x16: U32, +x17: U32, +x18: U32, +x19: U32, +x20: U32, +x21: U32, +x22: U32, +x23: U32, +x24: U32, +x25: U32, +x26: U32, +x27: U32, +x28: U32, +x29: U32, +x30: U32, +x31: U32, +x32: U32, +x33: U32, +x34: U32, +x35: U32, +x36: U32, +x37: U32, +x38: U32, +x39: U32, +x40: U32, +x41: U32, +x42: U32, r: Vs(), h: Has(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Con{x34, Con{x35, Con{x36, Con{x37, Con{x38, Con{x39, Con{x40, Con{x41, Con{x42, r}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}})) -> Goal(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Con{x34, Con{x35, Con{x36, Con{x37, Con{x38, Con{x39, Con{x40, Con{x41, Con{x42, r}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}):
  match r h:
    case Nil{} h:
      no(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Con{x34, Con{x35, Con{x36, Con{x37, Con{x38, Con{x39, Con{x40, Con{x41, Con{x42, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, {==}, h)
    case Con{+x, +t} h:
      step44(rel, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x, t, h)

def step42(+rel: U32, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, +x16: U32, +x17: U32, +x18: U32, +x19: U32, +x20: U32, +x21: U32, +x22: U32, +x23: U32, +x24: U32, +x25: U32, +x26: U32, +x27: U32, +x28: U32, +x29: U32, +x30: U32, +x31: U32, +x32: U32, +x33: U32, +x34: U32, +x35: U32, +x36: U32, +x37: U32, +x38: U32, +x39: U32, +x40: U32, +x41: U32, r: Vs(), h: Has(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Con{x34, Con{x35, Con{x36, Con{x37, Con{x38, Con{x39, Con{x40, Con{x41, r}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}})) -> Goal(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Con{x34, Con{x35, Con{x36, Con{x37, Con{x38, Con{x39, Con{x40, Con{x41, r}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}):
  match r h:
    case Nil{} h:
      no(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Con{x34, Con{x35, Con{x36, Con{x37, Con{x38, Con{x39, Con{x40, Con{x41, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, {==}, h)
    case Con{+x, +t} h:
      step43(rel, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x, t, h)

def step41(+rel: U32, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, +x16: U32, +x17: U32, +x18: U32, +x19: U32, +x20: U32, +x21: U32, +x22: U32, +x23: U32, +x24: U32, +x25: U32, +x26: U32, +x27: U32, +x28: U32, +x29: U32, +x30: U32, +x31: U32, +x32: U32, +x33: U32, +x34: U32, +x35: U32, +x36: U32, +x37: U32, +x38: U32, +x39: U32, +x40: U32, r: Vs(), h: Has(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Con{x34, Con{x35, Con{x36, Con{x37, Con{x38, Con{x39, Con{x40, r}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}})) -> Goal(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Con{x34, Con{x35, Con{x36, Con{x37, Con{x38, Con{x39, Con{x40, r}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}):
  match r h:
    case Nil{} h:
      no(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Con{x34, Con{x35, Con{x36, Con{x37, Con{x38, Con{x39, Con{x40, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, {==}, h)
    case Con{+x, +t} h:
      step42(rel, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x, t, h)

def step40(+rel: U32, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, +x16: U32, +x17: U32, +x18: U32, +x19: U32, +x20: U32, +x21: U32, +x22: U32, +x23: U32, +x24: U32, +x25: U32, +x26: U32, +x27: U32, +x28: U32, +x29: U32, +x30: U32, +x31: U32, +x32: U32, +x33: U32, +x34: U32, +x35: U32, +x36: U32, +x37: U32, +x38: U32, +x39: U32, r: Vs(), h: Has(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Con{x34, Con{x35, Con{x36, Con{x37, Con{x38, Con{x39, r}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}})) -> Goal(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Con{x34, Con{x35, Con{x36, Con{x37, Con{x38, Con{x39, r}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}):
  match r h:
    case Nil{} h:
      no(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Con{x34, Con{x35, Con{x36, Con{x37, Con{x38, Con{x39, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, {==}, h)
    case Con{+x, +t} h:
      step41(rel, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x, t, h)

def step39(+rel: U32, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, +x16: U32, +x17: U32, +x18: U32, +x19: U32, +x20: U32, +x21: U32, +x22: U32, +x23: U32, +x24: U32, +x25: U32, +x26: U32, +x27: U32, +x28: U32, +x29: U32, +x30: U32, +x31: U32, +x32: U32, +x33: U32, +x34: U32, +x35: U32, +x36: U32, +x37: U32, +x38: U32, r: Vs(), h: Has(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Con{x34, Con{x35, Con{x36, Con{x37, Con{x38, r}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}})) -> Goal(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Con{x34, Con{x35, Con{x36, Con{x37, Con{x38, r}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}):
  match r h:
    case Nil{} h:
      no(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Con{x34, Con{x35, Con{x36, Con{x37, Con{x38, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, {==}, h)
    case Con{+x, +t} h:
      step40(rel, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x, t, h)

def step38(+rel: U32, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, +x16: U32, +x17: U32, +x18: U32, +x19: U32, +x20: U32, +x21: U32, +x22: U32, +x23: U32, +x24: U32, +x25: U32, +x26: U32, +x27: U32, +x28: U32, +x29: U32, +x30: U32, +x31: U32, +x32: U32, +x33: U32, +x34: U32, +x35: U32, +x36: U32, +x37: U32, r: Vs(), h: Has(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Con{x34, Con{x35, Con{x36, Con{x37, r}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}})) -> Goal(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Con{x34, Con{x35, Con{x36, Con{x37, r}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}):
  match r h:
    case Nil{} h:
      no(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Con{x34, Con{x35, Con{x36, Con{x37, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, {==}, h)
    case Con{+x, +t} h:
      step39(rel, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x, t, h)

def step37(+rel: U32, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, +x16: U32, +x17: U32, +x18: U32, +x19: U32, +x20: U32, +x21: U32, +x22: U32, +x23: U32, +x24: U32, +x25: U32, +x26: U32, +x27: U32, +x28: U32, +x29: U32, +x30: U32, +x31: U32, +x32: U32, +x33: U32, +x34: U32, +x35: U32, +x36: U32, r: Vs(), h: Has(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Con{x34, Con{x35, Con{x36, r}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}})) -> Goal(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Con{x34, Con{x35, Con{x36, r}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}):
  match r h:
    case Nil{} h:
      no(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Con{x34, Con{x35, Con{x36, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, {==}, h)
    case Con{+x, +t} h:
      step38(rel, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x, t, h)

def step36(+rel: U32, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, +x16: U32, +x17: U32, +x18: U32, +x19: U32, +x20: U32, +x21: U32, +x22: U32, +x23: U32, +x24: U32, +x25: U32, +x26: U32, +x27: U32, +x28: U32, +x29: U32, +x30: U32, +x31: U32, +x32: U32, +x33: U32, +x34: U32, +x35: U32, r: Vs(), h: Has(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Con{x34, Con{x35, r}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}})) -> Goal(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Con{x34, Con{x35, r}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}):
  match r h:
    case Nil{} h:
      no(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Con{x34, Con{x35, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, {==}, h)
    case Con{+x, +t} h:
      step37(rel, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x, t, h)

def step35(+rel: U32, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, +x16: U32, +x17: U32, +x18: U32, +x19: U32, +x20: U32, +x21: U32, +x22: U32, +x23: U32, +x24: U32, +x25: U32, +x26: U32, +x27: U32, +x28: U32, +x29: U32, +x30: U32, +x31: U32, +x32: U32, +x33: U32, +x34: U32, r: Vs(), h: Has(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Con{x34, r}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}})) -> Goal(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Con{x34, r}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}):
  match r h:
    case Nil{} h:
      no(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Con{x34, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, {==}, h)
    case Con{+x, +t} h:
      step36(rel, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x, t, h)

def step34(+rel: U32, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, +x16: U32, +x17: U32, +x18: U32, +x19: U32, +x20: U32, +x21: U32, +x22: U32, +x23: U32, +x24: U32, +x25: U32, +x26: U32, +x27: U32, +x28: U32, +x29: U32, +x30: U32, +x31: U32, +x32: U32, +x33: U32, r: Vs(), h: Has(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, r}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}})) -> Goal(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, r}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}):
  match r h:
    case Nil{} h:
      no(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Con{x33, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, {==}, h)
    case Con{+x, +t} h:
      step35(rel, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x, t, h)

def step33(+rel: U32, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, +x16: U32, +x17: U32, +x18: U32, +x19: U32, +x20: U32, +x21: U32, +x22: U32, +x23: U32, +x24: U32, +x25: U32, +x26: U32, +x27: U32, +x28: U32, +x29: U32, +x30: U32, +x31: U32, +x32: U32, r: Vs(), h: Has(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, r}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}})) -> Goal(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, r}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}):
  match r h:
    case Nil{} h:
      no(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Con{x32, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, {==}, h)
    case Con{+x, +t} h:
      step34(rel, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x, t, h)

def step32(+rel: U32, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, +x16: U32, +x17: U32, +x18: U32, +x19: U32, +x20: U32, +x21: U32, +x22: U32, +x23: U32, +x24: U32, +x25: U32, +x26: U32, +x27: U32, +x28: U32, +x29: U32, +x30: U32, +x31: U32, r: Vs(), h: Has(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, r}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}})) -> Goal(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, r}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}):
  match r h:
    case Nil{} h:
      no(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Con{x31, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, {==}, h)
    case Con{+x, +t} h:
      step33(rel, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x, t, h)

def step31(+rel: U32, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, +x16: U32, +x17: U32, +x18: U32, +x19: U32, +x20: U32, +x21: U32, +x22: U32, +x23: U32, +x24: U32, +x25: U32, +x26: U32, +x27: U32, +x28: U32, +x29: U32, +x30: U32, r: Vs(), h: Has(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, r}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}})) -> Goal(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, r}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}):
  match r h:
    case Nil{} h:
      no(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Con{x30, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, {==}, h)
    case Con{+x, +t} h:
      step32(rel, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x, t, h)

def step30(+rel: U32, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, +x16: U32, +x17: U32, +x18: U32, +x19: U32, +x20: U32, +x21: U32, +x22: U32, +x23: U32, +x24: U32, +x25: U32, +x26: U32, +x27: U32, +x28: U32, +x29: U32, r: Vs(), h: Has(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, r}}}}}}}}}}}}}}}}}}}}}}}}}}}}}})) -> Goal(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, r}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}):
  match r h:
    case Nil{} h:
      no(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Con{x29, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, {==}, h)
    case Con{+x, +t} h:
      step31(rel, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x, t, h)

def step29(+rel: U32, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, +x16: U32, +x17: U32, +x18: U32, +x19: U32, +x20: U32, +x21: U32, +x22: U32, +x23: U32, +x24: U32, +x25: U32, +x26: U32, +x27: U32, +x28: U32, r: Vs(), h: Has(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, r}}}}}}}}}}}}}}}}}}}}}}}}}}}}})) -> Goal(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, r}}}}}}}}}}}}}}}}}}}}}}}}}}}}}):
  match r h:
    case Nil{} h:
      no(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Con{x28, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, {==}, h)
    case Con{+x, +t} h:
      step30(rel, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x, t, h)

def step28(+rel: U32, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, +x16: U32, +x17: U32, +x18: U32, +x19: U32, +x20: U32, +x21: U32, +x22: U32, +x23: U32, +x24: U32, +x25: U32, +x26: U32, +x27: U32, r: Vs(), h: Has(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, r}}}}}}}}}}}}}}}}}}}}}}}}}}}})) -> Goal(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, r}}}}}}}}}}}}}}}}}}}}}}}}}}}}):
  match r h:
    case Nil{} h:
      no(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Con{x27, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, {==}, h)
    case Con{+x, +t} h:
      step29(rel, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x, t, h)

def step27(+rel: U32, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, +x16: U32, +x17: U32, +x18: U32, +x19: U32, +x20: U32, +x21: U32, +x22: U32, +x23: U32, +x24: U32, +x25: U32, +x26: U32, r: Vs(), h: Has(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, r}}}}}}}}}}}}}}}}}}}}}}}}}}})) -> Goal(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, r}}}}}}}}}}}}}}}}}}}}}}}}}}}):
  match r h:
    case Nil{} h:
      no(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Con{x26, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}, {==}, h)
    case Con{+x, +t} h:
      step28(rel, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x, t, h)

def step26(+rel: U32, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, +x16: U32, +x17: U32, +x18: U32, +x19: U32, +x20: U32, +x21: U32, +x22: U32, +x23: U32, +x24: U32, +x25: U32, r: Vs(), h: Has(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, r}}}}}}}}}}}}}}}}}}}}}}}}}})) -> Goal(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, r}}}}}}}}}}}}}}}}}}}}}}}}}}):
  match r h:
    case Nil{} h:
      no(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Con{x25, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}}}, {==}, h)
    case Con{+x, +t} h:
      step27(rel, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x, t, h)

def step25(+rel: U32, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, +x16: U32, +x17: U32, +x18: U32, +x19: U32, +x20: U32, +x21: U32, +x22: U32, +x23: U32, +x24: U32, r: Vs(), h: Has(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, r}}}}}}}}}}}}}}}}}}}}}}}}})) -> Goal(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, r}}}}}}}}}}}}}}}}}}}}}}}}}):
  match r h:
    case Nil{} h:
      no(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Con{x24, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}}, {==}, h)
    case Con{+x, +t} h:
      step26(rel, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x, t, h)

def step24(+rel: U32, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, +x16: U32, +x17: U32, +x18: U32, +x19: U32, +x20: U32, +x21: U32, +x22: U32, +x23: U32, r: Vs(), h: Has(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, r}}}}}}}}}}}}}}}}}}}}}}}})) -> Goal(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, r}}}}}}}}}}}}}}}}}}}}}}}}):
  match r h:
    case Nil{} h:
      no(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Con{x23, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}, {==}, h)
    case Con{+x, +t} h:
      step25(rel, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x, t, h)

def step23(+rel: U32, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, +x16: U32, +x17: U32, +x18: U32, +x19: U32, +x20: U32, +x21: U32, +x22: U32, r: Vs(), h: Has(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, r}}}}}}}}}}}}}}}}}}}}}}})) -> Goal(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, r}}}}}}}}}}}}}}}}}}}}}}}):
  match r h:
    case Nil{} h:
      no(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Con{x22, Nil{}}}}}}}}}}}}}}}}}}}}}}}}, {==}, h)
    case Con{+x, +t} h:
      step24(rel, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x, t, h)

def step22(+rel: U32, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, +x16: U32, +x17: U32, +x18: U32, +x19: U32, +x20: U32, +x21: U32, r: Vs(), h: Has(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, r}}}}}}}}}}}}}}}}}}}}}})) -> Goal(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, r}}}}}}}}}}}}}}}}}}}}}}):
  match r h:
    case Nil{} h:
      no(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Con{x21, Nil{}}}}}}}}}}}}}}}}}}}}}}}, {==}, h)
    case Con{+x, +t} h:
      step23(rel, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x, t, h)

def step21(+rel: U32, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, +x16: U32, +x17: U32, +x18: U32, +x19: U32, +x20: U32, r: Vs(), h: Has(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, r}}}}}}}}}}}}}}}}}}}}})) -> Goal(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, r}}}}}}}}}}}}}}}}}}}}}):
  match r h:
    case Nil{} h:
      no(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Con{x20, Nil{}}}}}}}}}}}}}}}}}}}}}}, {==}, h)
    case Con{+x, +t} h:
      step22(rel, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x, t, h)

def step20(+rel: U32, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, +x16: U32, +x17: U32, +x18: U32, +x19: U32, r: Vs(), h: Has(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, r}}}}}}}}}}}}}}}}}}}})) -> Goal(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, r}}}}}}}}}}}}}}}}}}}}):
  match r h:
    case Nil{} h:
      no(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Con{x19, Nil{}}}}}}}}}}}}}}}}}}}}}, {==}, h)
    case Con{+x, +t} h:
      step21(rel, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x, t, h)

def step19(+rel: U32, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, +x16: U32, +x17: U32, +x18: U32, r: Vs(), h: Has(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, r}}}}}}}}}}}}}}}}}}})) -> Goal(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, r}}}}}}}}}}}}}}}}}}}):
  match r h:
    case Nil{} h:
      no(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Con{x18, Nil{}}}}}}}}}}}}}}}}}}}}, {==}, h)
    case Con{+x, +t} h:
      step20(rel, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x, t, h)

def step18(+rel: U32, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, +x16: U32, +x17: U32, r: Vs(), h: Has(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, r}}}}}}}}}}}}}}}}}})) -> Goal(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, r}}}}}}}}}}}}}}}}}}):
  match r h:
    case Nil{} h:
      no(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Con{x17, Nil{}}}}}}}}}}}}}}}}}}}, {==}, h)
    case Con{+x, +t} h:
      step19(rel, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x, t, h)

def step17(+rel: U32, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, +x16: U32, r: Vs(), h: Has(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, r}}}}}}}}}}}}}}}}})) -> Goal(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, r}}}}}}}}}}}}}}}}}):
  match r h:
    case Nil{} h:
      no(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Con{x16, Nil{}}}}}}}}}}}}}}}}}}, {==}, h)
    case Con{+x, +t} h:
      step18(rel, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x, t, h)

def step16(+rel: U32, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, +x15: U32, r: Vs(), h: Has(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, r}}}}}}}}}}}}}}}})) -> Goal(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, r}}}}}}}}}}}}}}}}):
  match r h:
    case Nil{} h:
      no(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Con{x15, Nil{}}}}}}}}}}}}}}}}}, {==}, h)
    case Con{+x, +t} h:
      step17(rel, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x, t, h)

def step15(+rel: U32, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, +x14: U32, r: Vs(), h: Has(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, r}}}}}}}}}}}}}}})) -> Goal(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, r}}}}}}}}}}}}}}}):
  match r h:
    case Nil{} h:
      no(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Con{x14, Nil{}}}}}}}}}}}}}}}}, {==}, h)
    case Con{+x, +t} h:
      step16(rel, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x, t, h)

def step14(+rel: U32, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, +x13: U32, r: Vs(), h: Has(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, r}}}}}}}}}}}}}})) -> Goal(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, r}}}}}}}}}}}}}}):
  match r h:
    case Nil{} h:
      no(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, Nil{}}}}}}}}}}}}}}}, {==}, h)
    case Con{+x, +t} h:
      step15(rel, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x, t, h)

def step13(+rel: U32, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, +x12: U32, r: Vs(), h: Has(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, r}}}}}}}}}}}}})) -> Goal(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, r}}}}}}}}}}}}}):
  match r h:
    case Nil{} h:
      no(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Nil{}}}}}}}}}}}}}}, {==}, h)
    case Con{+x, +t} h:
      step14(rel, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x, t, h)

def step12(+rel: U32, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, +x11: U32, r: Vs(), h: Has(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, r}}}}}}}}}}}})) -> Goal(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, r}}}}}}}}}}}}):
  match r h:
    case Nil{} h:
      no(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Nil{}}}}}}}}}}}}}, {==}, h)
    case Con{+x, +t} h:
      step13(rel, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x, t, h)

def step11(+rel: U32, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, +x10: U32, r: Vs(), h: Has(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, r}}}}}}}}}}})) -> Goal(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, r}}}}}}}}}}}):
  match r h:
    case Nil{} h:
      no(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Nil{}}}}}}}}}}}}, {==}, h)
    case Con{+x, +t} h:
      step12(rel, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x, t, h)

def step10(+rel: U32, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, +x9: U32, r: Vs(), h: Has(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, r}}}}}}}}}})) -> Goal(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, r}}}}}}}}}}):
  match r h:
    case Nil{} h:
      no(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Nil{}}}}}}}}}}}, {==}, h)
    case Con{+x, +t} h:
      step11(rel, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x, t, h)

def step9(+rel: U32, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, +x8: U32, r: Vs(), h: Has(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, r}}}}}}}}})) -> Goal(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, r}}}}}}}}}):
  match r h:
    case Nil{} h:
      no(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Nil{}}}}}}}}}}, {==}, h)
    case Con{+x, +t} h:
      step10(rel, x0, x1, x2, x3, x4, x5, x6, x7, x8, x, t, h)

def step8(+rel: U32, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, +x7: U32, r: Vs(), h: Has(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, r}}}}}}}})) -> Goal(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, r}}}}}}}}):
  match r h:
    case Nil{} h:
      no(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Nil{}}}}}}}}}, {==}, h)
    case Con{+x, +t} h:
      step9(rel, x0, x1, x2, x3, x4, x5, x6, x7, x, t, h)

def step7(+rel: U32, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, +x6: U32, r: Vs(), h: Has(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, r}}}}}}})) -> Goal(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, r}}}}}}}):
  match r h:
    case Nil{} h:
      no(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Nil{}}}}}}}}, {==}, h)
    case Con{+x, +t} h:
      step8(rel, x0, x1, x2, x3, x4, x5, x6, x, t, h)

def step6(+rel: U32, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +x5: U32, r: Vs(), h: Has(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, r}}}}}})) -> Goal(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, r}}}}}}):
  match r h:
    case Nil{} h:
      no(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Nil{}}}}}}}, {==}, h)
    case Con{+x, +t} h:
      step7(rel, x0, x1, x2, x3, x4, x5, x, t, h)

def step5(+rel: U32, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, r: Vs(), h: Has(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, r}}}}})) -> Goal(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, r}}}}}):
  match r h:
    case Nil{} h:
      no(rel, Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Nil{}}}}}}, {==}, h)
    case Con{+x, +t} h:
      step6(rel, x0, x1, x2, x3, x4, x, t, h)

def step4(+rel: U32, +x0: U32, +x1: U32, +x2: U32, +x3: U32, r: Vs(), h: Has(rel, Con{x0, Con{x1, Con{x2, Con{x3, r}}}})) -> Goal(rel, Con{x0, Con{x1, Con{x2, Con{x3, r}}}}):
  match r h:
    case Nil{} h:
      no(rel, Con{x0, Con{x1, Con{x2, Con{x3, Nil{}}}}}, {==}, h)
    case Con{+x, +t} h:
      step5(rel, x0, x1, x2, x3, x, t, h)

def step3(+rel: U32, +x0: U32, +x1: U32, +x2: U32, r: Vs(), h: Has(rel, Con{x0, Con{x1, Con{x2, r}}})) -> Goal(rel, Con{x0, Con{x1, Con{x2, r}}}):
  match r h:
    case Nil{} h:
      no(rel, Con{x0, Con{x1, Con{x2, Nil{}}}}, {==}, h)
    case Con{+x, +t} h:
      step4(rel, x0, x1, x2, x, t, h)

def step2(+rel: U32, +x0: U32, +x1: U32, r: Vs(), h: Has(rel, Con{x0, Con{x1, r}})) -> Goal(rel, Con{x0, Con{x1, r}}):
  match r h:
    case Nil{} h:
      no(rel, Con{x0, Con{x1, Nil{}}}, {==}, h)
    case Con{+x, +t} h:
      step3(rel, x0, x1, x, t, h)

def step1(+rel: U32, +x0: U32, r: Vs(), h: Has(rel, Con{x0, r})) -> Goal(rel, Con{x0, r}):
  match r h:
    case Nil{} h:
      no(rel, Con{x0, Nil{}}, {==}, h)
    case Con{+x, +t} h:
      step2(rel, x0, x, t, h)

def step0(+rel: U32, r: Vs(), h: Has(rel, r)) -> Goal(rel, r):
  match r h:
    case Nil{} h:
      no(rel, Nil{}, {==}, h)
    case Con{+x, +t} h:
      step1(rel, x, t, h)

# LEMMA
def owns(+rel: U32, +xs: Vs(), h: Has(rel, xs)) -> Goal(rel, xs):
  step0(rel, xs, h)
