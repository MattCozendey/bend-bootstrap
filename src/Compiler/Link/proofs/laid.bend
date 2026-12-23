# Link: the functions of a linked program, by their numbers
# =========================================================
#
# Slots.of: the functions of the linker as slots of a module. laid: the function u of a home
# is at its number. placed, from, export: what Sl.Good says of these slots.

import Base
import ../../Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/num.bend as N
import ../../shared/wasm/valid.bend as V
import ../impl.bend as Lk
import ../numbers.bend as Nb
import ./nums.bend as Nu
import ./object.bend as Oj
import ./slots.bend as Sl
import ./homes.bend as Hm
import ./homes_find.bend as Fd
import ./fn_laws.bend as FnLaws

def Ns() -> Data:
  List<&2, Nb.Slot>

def Hs() -> Data:
  List<&2, Fd.Home>

# the function u of the functions m of a home
def Pick(m: Maybe<&2, Hm.Ss()>, u: Nat) -> Sl.Slot:
  match m:
    case Some{ts}:
      Maybe.default(&2, Sl.Slot, List.get(&2, Sl.Slot, ts, u), Sl.Slot.empty{})
    case None{}:
      Sl.Slot.empty{}

def Slot.of(s: Nb.Slot, +hs: Hs()) -> Sl.Slot:
  match s:
    case Nb.Slot.fn{h, u, _}:
      Pick(Fd.Find(hs, h), u)
    case Nb.Slot.empty{}:
      Sl.Slot.empty{}

def Slots.of(ss: Ns(), +hs: Hs()) -> Hm.Ss():
  match ss:
    case Nil{}:
      Nil{}
    case Con{s, rest}:
      Con{Slot.of(s, hs), Slots.of(rest, hs)}

def of.get(ss: Ns(), i: Nat, +s: Nb.Slot, +hs: Hs(), e: {List.get(&2, Nb.Slot, ss, i) == Some{s} : Maybe<&2, Nb.Slot>}) -> {Sl.At(Slots.of(ss, hs), i) == Some{Slot.of(s, hs)} : Maybe<&2, Sl.Slot>}:
  match ss i:
    case Nil{} +j:
      K.none.some(Nb.Slot, {Sl.At(Nil{}, j) == Some{Slot.of(s, hs)} : Maybe<&2, Sl.Slot>}, s, e)
    case Con{+x, _} 0n:
      Equal.cong(Nb.Slot, Maybe<&2, Sl.Slot>, y => Some{Slot.of(y, hs)}, x, s, K.some.inj(Nb.Slot, x, s, e))
    case Con{_, +rest} 1n+j:
      of.get(rest, j, s, hs, e)

def of.len(ss: Ns(), +hs: Hs()) -> {List.length(&2, Sl.Slot, Slots.of(ss, hs)) == List.length(&2, Nb.Slot, ss) : Nat}:
  match ss:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, Sl.Slot, Slots.of(rest, hs)), List.length(&2, Nb.Slot, rest), of.len(rest, hs))

# Numbers
# -------

# the linker made n of the homes hs, and nb are its functions in the order of their numbers
def Given(+hs: Hs(), n: Nu.Nums, +nb: Ns()) -> Data:
  match n:
    case Nu.Nums{+rt, +ps, +l}:
      K.P2({Nu.Homes(rt, ps) == Fd.Objs(hs) : List<&2, Nb.Part>}, K.P2({nb == Nb.Linked.slots(l) : Ns()}, Nu.Made(Nu.Nums{rt, ps, l})))

# the number of the function u of the home h
def Num(n: Nu.Nums, h: Nt.Home, u: Nat) -> Nat:
  match n:
    case Nu.Nums{_, _, l}:
      U32.to_nat(Nb.Num.fn(l, h, u))

def law.at(n: Nu.Nums, +hs: Hs(), +nb: Ns(), +h: Nt.Home, +ts: Hm.Ss(), +u: Nat, +b: Ob.Body, g: Given(hs, n, nb), f: {Fd.Find(hs, h) == Some{ts} : Maybe<&2, Hm.Ss()>}, e: {List.get(&2, Ob.Body, Lk.Obj.bodies(Hm.Obj(ts)), u) == Some{b} : Maybe<&2, Ob.Body>}) ->
  {List.get(&2, Nb.Slot, nb, Num(n, h, u)) == Some{Nb.Slot.fn{h, u, b}} : Maybe<&2, Nb.Slot>}:
  match n:
    case Nu.Nums{+rt, +ps, +l}:
      (eh, g1) = g
      (en, g2) = g1
      (+el, g3) = g2
      (new, fits) = g3
      %Equal.sym(Ns(), nb, Nb.Linked.slots(l), en) : {List.get(&2, Nb.Slot, _, U32.to_nat(Nb.Num.fn(l, h, u))) == Some{Nb.Slot.fn{h, u, b}} : Maybe<&2, Nb.Slot>}
      %Equal.sym(Lk.Linked, l, Nb.Parts.linked(rt, ps), el) : {List.get(&2, Nb.Slot, Nb.Linked.slots(_), U32.to_nat(Nb.Num.fn(_, h, u))) == Some{Nb.Slot.fn{h, u, b}} : Maybe<&2, Nb.Slot>}
      Nb.a_function_is_at_its_number(rt, ps, new, (%el : {Lk.Linked.fits(_) == True{} : Bool}; fits : {Lk.Linked.fits(Nb.Parts.linked(rt, ps)) == True{} : Bool}), h, Hm.Obj(ts), u, b,
        (%Equal.sym(List<&2, Nb.Part>, Nu.Homes(rt, ps), Fd.Objs(hs), eh) : {Nb.Parts.find(_, h) == Some{Hm.Obj(ts)} : Maybe<&2, Ob.Obj>}; Fd.found(hs, h, ts, f) : {Nb.Parts.find(Nu.Homes(rt, ps), h) == Some{Hm.Obj(ts)} : Maybe<&2, Ob.Obj>}), e)

def pick.some(+ts: Hm.Ss(), +u: Nat, +s: Sl.Slot, e: {List.get(&2, Sl.Slot, ts, u) == Some{s} : Maybe<&2, Sl.Slot>}) -> {Some{Pick(Some{ts}, u)} == Some{s} : Maybe<&2, Sl.Slot>}:
  %Equal.sym(Maybe<&2, Sl.Slot>, List.get(&2, Sl.Slot, ts, u), Some{s}, e) : {Some{Maybe.default(&2, Sl.Slot, _, Sl.Slot.empty{})} == Some{s} : Maybe<&2, Sl.Slot>}
  {==}

# the function u of an object that has the functions ts
def body(+n: Nu.Nums, +ts: Hm.Ss(), +u: Nat, +s: Sl.Slot, e: {List.get(&2, Sl.Slot, ts, u) == Some{s} : Maybe<&2, Sl.Slot>}) -> Hm.Has(Lk.Obj.bodies(Hm.Obj(ts)), u):
  Hm.has(Lk.Obj.bodies(Hm.Obj(ts)), ts, u, s, n, Oj.Obj.tabs(Hm.Obj(ts)), Hm.whole(ts, n), e)

def laid.of(+n: Nu.Nums, +hs: Hs(), +nb: Ns(), +h: Nt.Home, +ts: Hm.Ss(), +u: Nat, +s: Sl.Slot, +g: Given(hs, n, nb), +f: {Fd.Find(hs, h) == Some{ts} : Maybe<&2, Hm.Ss()>}, +e: {List.get(&2, Sl.Slot, ts, u) == Some{s} : Maybe<&2, Sl.Slot>}, q: Hm.Has(Lk.Obj.bodies(Hm.Obj(ts)), u)) ->
  {Sl.At(Slots.of(nb, hs), Num(n, h, u)) == Some{s} : Maybe<&2, Sl.Slot>}:
  (+b, eb) = q
  Equal.trans(Maybe<&2, Sl.Slot>, Sl.At(Slots.of(nb, hs), Num(n, h, u)), Some{Pick(Fd.Find(hs, h), u)}, Some{s}, of.get(nb, Num(n, h, u), Nb.Slot.fn{h, u, b}, hs, law.at(n, hs, nb, h, ts, u, b, g, f, eb)),
    (%Equal.sym(Maybe<&2, Hm.Ss()>, Fd.Find(hs, h), Some{ts}, f) : {Some{Pick(_, u)} == Some{s} : Maybe<&2, Sl.Slot>}; pick.some(ts, u, s, e)))

# s is the function u of the home h, whose functions are ts
def laid(+n: Nu.Nums, +hs: Hs(), +nb: Ns(), +h: Nt.Home, +ts: Hm.Ss(), +u: Nat, +s: Sl.Slot, +g: Given(hs, n, nb), +f: {Fd.Find(hs, h) == Some{ts} : Maybe<&2, Hm.Ss()>}, +e: {List.get(&2, Sl.Slot, ts, u) == Some{s} : Maybe<&2, Sl.Slot>}) -> {Sl.At(Slots.of(nb, hs), Num(n, h, u)) == Some{s} : Maybe<&2, Sl.Slot>}:
  laid.of(n, hs, nb, h, ts, u, s, g, f, e, body(n, ts, u, s, e))

# The numbers of the runtime
# --------------------------

def bump.le(b: Bool, -a: Nat, -p: Nat, h: {Nat.is_le(a, p) == True{} : Bool}) -> {Nat.is_le(N.bump(b, a), 1n+p) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      h

def low.le(u: Nat, +w: Nat) -> {Nat.is_le(N.to(w, N.from(w, u)), u) == True{} : Bool}:
  match u:
    case 0n:
      %Equal.sym(Nat, N.to(w, Word.zero(w)), 0n, N.to.zero(w)) : {Nat.is_le(_, 0n) == True{} : Bool}
      {==}
    case 1n++p:
      %Equal.sym(Nat, N.to(w, Word.inc(w, N.from(w, p))), N.bump(N.full(w, N.from(w, p)), N.to(w, N.from(w, p))), N.inc.nat(w, N.from(w, p))) : {Nat.is_le(_, 1n+p) == True{} : Bool}
      bump.le(N.full(w, N.from(w, p)), N.to(w, N.from(w, p)), p, low.le(p, w))

# 32 bits of u are no more than u
def bits.le(+u: Nat) -> {Nat.is_le(U32.to_nat(U32.from_nat(u)), u) == True{} : Bool}:
  %Equal.sym(U32, U32.from_nat(u), U32{N.from(32n, u)}, N.u32.from(u)) : {Nat.is_le(U32.to_nat(_), u) == True{} : Bool}
  low.le(u, 32n)

def Below(-ts: Hm.Ss(), -v: Nat) -> Data:
  Sigma<&2, &2, Sl.Slot, t => {List.get(&2, Sl.Slot, ts, v) == Some{t} : Maybe<&2, Sl.Slot>}>

def below(ts: Hm.Ss(), u: Nat, v: Nat, +s: Sl.Slot, e: {List.get(&2, Sl.Slot, ts, u) == Some{s} : Maybe<&2, Sl.Slot>}, h: {Nat.is_le(v, u) == True{} : Bool}) -> Below(ts, v):
  match ts u v:
    case Nil{} _ +w:
      K.none.some(Sl.Slot, Below(Nil{}, w), s, e)
    case Con{+x, _} _ 0n:
      (x, {==})
    case Con{_, +rest} 1n+p 1n+q:
      below(rest, p, q, s, e, h)
    case Con{+x, +rest} 0n 1n++q:
      K.ff(Below(Con{x, rest}, 1n+q), h)

def Slot.num(s: Nb.Slot) -> Nat:
  match s:
    case Nb.Slot.fn{_, u, _}:
      u
    case Nb.Slot.empty{}:
      0n

def Slot.or(m: Maybe<&2, Nb.Slot>) -> Nat:
  match m:
    case Some{s}:
      Slot.num(s)
    case None{}:
      0n

def num.rt(n: Nu.Nums, -u: Nat) -> {Num(n, Nt.Home.rt{}, u) == U32.to_nat(U32.from_nat(u)) : Nat}:
  match n:
    case Nu.Nums{_, _, _}:
      {==}

def small.of(+n: Nu.Nums, +hs: Hs(), +nb: Ns(), +ts: Hm.Ss(), +u: Nat, +g: Given(hs, n, nb), +f: {Fd.Find(hs, Nt.Home.rt{}) == Some{ts} : Maybe<&2, Hm.Ss()>}, +v: Nat, +ev: {U32.to_nat(U32.from_nat(u)) == v : Nat}, qb: Hm.Has(Lk.Obj.bodies(Hm.Obj(ts)), u), qc: Hm.Has(Lk.Obj.bodies(Hm.Obj(ts)), v)) -> {v == u : Nat}:
  (+b, eb) = qb
  (+c, ec) = qc
  +vu = {Equal.trans(Nat, Num(n, Nt.Home.rt{}, u), U32.to_nat(U32.from_nat(u)), v, num.rt(n, u), ev) : {Num(n, Nt.Home.rt{}, u) == v : Nat}}
  +vv = {Equal.trans(Nat, Num(n, Nt.Home.rt{}, v), U32.to_nat(U32.from_nat(v)), v, num.rt(n, v), (%ev : {U32.to_nat(U32.from_nat(_)) == _ : Nat}; Equal.cong(U32, Nat, x => U32.to_nat(x), U32.from_nat(U32.to_nat(U32.from_nat(u))), U32.from_nat(u), V.back(U32.from_nat(u))))) : {Num(n, Nt.Home.rt{}, v) == v : Nat}}
  +p = {(%vu : {List.get(&2, Nb.Slot, nb, _) == Some{Nb.Slot.fn{Nt.Home.rt{}, u, b}} : Maybe<&2, Nb.Slot>}; law.at(n, hs, nb, Nt.Home.rt{}, ts, u, b, g, f, eb)) : {List.get(&2, Nb.Slot, nb, v) == Some{Nb.Slot.fn{Nt.Home.rt{}, u, b}} : Maybe<&2, Nb.Slot>}}
  +q = {(%vv : {List.get(&2, Nb.Slot, nb, _) == Some{Nb.Slot.fn{Nt.Home.rt{}, v, c}} : Maybe<&2, Nb.Slot>}; law.at(n, hs, nb, Nt.Home.rt{}, ts, v, c, g, f, ec)) : {List.get(&2, Nb.Slot, nb, v) == Some{Nb.Slot.fn{Nt.Home.rt{}, v, c}} : Maybe<&2, Nb.Slot>}}
  Equal.cong(Maybe<&2, Nb.Slot>, Nat, m => Slot.or(m), Some{Nb.Slot.fn{Nt.Home.rt{}, v, c}}, Some{Nb.Slot.fn{Nt.Home.rt{}, u, b}},
    Equal.trans(Maybe<&2, Nb.Slot>, Some{Nb.Slot.fn{Nt.Home.rt{}, v, c}}, List.get(&2, Nb.Slot, nb, v), Some{Nb.Slot.fn{Nt.Home.rt{}, u, b}}, Equal.sym(Maybe<&2, Nb.Slot>, List.get(&2, Nb.Slot, nb, v), Some{Nb.Slot.fn{Nt.Home.rt{}, v, c}}, q), p))

def small.if(+n: Nu.Nums, +hs: Hs(), +nb: Ns(), +ts: Hm.Ss(), +u: Nat, +g: Given(hs, n, nb), +f: {Fd.Find(hs, Nt.Home.rt{}) == Some{ts} : Maybe<&2, Hm.Ss()>}, +s: Sl.Slot, +e: {List.get(&2, Sl.Slot, ts, u) == Some{s} : Maybe<&2, Sl.Slot>}, +v: Nat, +ev: {U32.to_nat(U32.from_nat(u)) == v : Nat}, q: Below(ts, v)) -> {v == u : Nat}:
  (+t, et) = q
  small.of(n, hs, nb, ts, u, g, f, v, ev, body(n, ts, u, s, e), body(n, ts, v, t, et))

# a function of the runtime has its own number: the function with the number that 32 bits
# make of u has the same place
def small(+n: Nu.Nums, +hs: Hs(), +nb: Ns(), +ts: Hm.Ss(), +u: Nat, +g: Given(hs, n, nb), +f: {Fd.Find(hs, Nt.Home.rt{}) == Some{ts} : Maybe<&2, Hm.Ss()>}, +s: Sl.Slot, +e: {List.get(&2, Sl.Slot, ts, u) == Some{s} : Maybe<&2, Sl.Slot>}) -> {U32.to_nat(U32.from_nat(u)) == u : Nat}:
  small.if(n, hs, nb, ts, u, g, f, s, e, U32.to_nat(U32.from_nat(u)), {==}, below(ts, u, U32.to_nat(U32.from_nat(u)), s, e, bits.le(u)))
