# Link: a number for each function
# ================================
#
# LAWS a_function_is_at_its_number and two_functions_have_two_numbers (../numbers.bend). A
# function of a home is at the number that the linker finds for it (num_at). One of the runtime
# is at its own number: the slots of the runtime are the first ones.

import Base
import ../../../Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../impl.bend as Lk
import ../numbers.bend as Nb
import ./num_func.bend as F
import ./num_reg.bend as G
import ./num_edit.bend as E
import ./num_state.bend as St
import ./num_hash.bend as Hs
import ./num_new.bend as Nw
import ./num_first.bend as Fi
import ./num_slots.bend as L
import ./num_parts.bend as P
import ./num_pages.bend as Pg
import ./num_known.bend as Kn
import ./num_whole.bend as W
import ./num_at.bend as At
import ./num_members.bend as Me
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/split.bend as By

# Numbers that are there
# ----------------------

def get.lt(-A: Data, xs: List<&2, A>, k: Nat, -x: A, e: {List.get(&2, A, xs, k) == Some{x} : Maybe<&2, A>}) -> {Nat.is_lt(k, List.length(&2, A, xs)) == True{} : Bool}:
  match xs k:
    case Nil{} +j:
      K.ff({Nat.is_lt(j, 0n) == True{} : Bool}, Equal.cong(Maybe<&2, A>, Bool, m => Maybe.is_some(&2, A, m), None{}, Some{x}, e))
    case Con{_, _} 0n:
      {==}
    case Con{_, +rest} 1n+j:
      get.lt(A, rest, j, x, e)

def fits.more(+n: Nat, h: {N.fits(27n, n) == True{} : Bool}) -> {N.fits(32n, n) == True{} : Bool}:
  N.fits.more(27n, 5n, n, h)

# there are fewer than 2^32 numbers
def total.fits(+deep: Nat, +l: Lk.Linked, +dp: Hs.Deep(deep), +g: W.Good(deep, l), +w: W.Fits(deep, l), +fits: {Lk.Linked.fits(l) == True{} : Bool}) -> {N.fits(32n, P.Total(W.All(deep, l))) == True{} : Bool}:
  %W.size(deep, l, dp, g, w) : {N.fits(32n, _) == True{} : Bool}
  fits.more(Lk.Linked.size(l), Fi.fits.size(l, fits))

# The runtime
# -----------

def funcs.get(bs: List<&2, Ob.Body>, u: Nat, +i: Nt.Home, +n: Nat, +r: L.Ss(), +s: L.Ns(), +b: Ob.Body, e: {List.get(&2, Ob.Body, bs, u) == Some{b} : Maybe<&2, Ob.Body>}) ->
  {List.get(&2, Nb.Slot, Nb.Slots.of(Lk.Funcs.slots(F.Fns.of(bs, i, n, Nil{}), r), s), u) == Some{Nb.Slot.fn{i, Nat.add(n, u), b}} : Maybe<&2, Nb.Slot>}:
  match bs u:
    case Nil{} +j:
      K.ff({List.get(&2, Nb.Slot, Nb.Slots.of(r, s), j) == Some{Nb.Slot.fn{i, Nat.add(n, j), b}} : Maybe<&2, Nb.Slot>}, Equal.cong(Maybe<&2, Ob.Body>, Bool, m => Maybe.is_some(&2, Ob.Body, m), None{}, Some{b}, e))
    case Con{+b0, _} 0n:
      %Equal.sym(Nat, Nat.add(n, 0n), n, K.add.zero(n)) : {Some{Nb.Slot.fn{i, n, b0}} == Some{Nb.Slot.fn{i, _, b}} : Maybe<&2, Nb.Slot>}
      Equal.cong(Maybe<&2, Ob.Body>, Maybe<&2, Nb.Slot>, m => Maybe.map(&2, Ob.Body, Nb.Slot, c => Nb.Slot.fn{i, n, c}, m), Some{b0}, Some{b}, e)
    case Con{_, +rest} 1n++j:
      %Equal.sym(Nat, Nat.add(n, 1n+j), Nat.add(1n+n, j), K.add.succ(n, j)) : {List.get(&2, Nb.Slot, Nb.Slots.of(Lk.Funcs.slots(F.Fns.of(rest, i, 1n+n, Nil{}), r), s), j) == Some{Nb.Slot.fn{i, _, b}} : Maybe<&2, Nb.Slot>}
      funcs.get(rest, j, i, 1n+n, r, s, b, e)

# FACT: the function u of the runtime is at the number u
def runtime.at(+deep: Nat, +l: Lk.Linked, +dp: Hs.Deep(deep), +g: G.Reg(), +rt: Ob.Obj, +e: {Lk.Linked.runtime(l) == rt : Ob.Obj}, +h: St.Paged(deep, g, l), +w: W.Fits(deep, l), +fits: {Lk.Linked.fits(l) == True{} : Bool}, +u: Nat, +b: Ob.Body, +fn: {List.get(&2, Ob.Body, Lk.Obj.bodies(rt), u) == Some{b} : Maybe<&2, Ob.Body>}) ->
  {List.get(&2, Nb.Slot, Nb.Parts.slots(W.All(deep, l)), U32.to_nat(U32.from_nat(u))) == Some{Nb.Slot.fn{Nt.Home.rt{}, u, b}} : Maybe<&2, Nb.Slot>}:
  (_, (+good, _)) = h
  +f = total.fits(deep, l, dp, good, w, fits)
  +i = {Nt.Home.rt{} : Nt.Home}
  +fr = Lk.Slots.free(Lk.Runtime.free(Lk.Obj.count(rt)), Nil{})
  +s = Nb.Parts.slots(W.Tail(deep, l))
  +at = {(%Equal.sym(Ob.Obj, Lk.Linked.runtime(l), rt, e) : {List.get(&2, Nb.Slot, Nb.Slots.of(Lk.Runtime.slots(_), s), u) == Some{Nb.Slot.fn{i, u, b}} : Maybe<&2, Nb.Slot>};
    (%Equal.sym(F.Fns(), Lk.Home.funcs(i, rt, Nil{}), F.Fns.of(Lk.Obj.bodies(rt), i, 0n, Nil{}), F.home.funcs(i, rt, Nil{})) : {List.get(&2, Nb.Slot, Nb.Slots.of(Lk.Funcs.slots(_, fr), s), u) == Some{Nb.Slot.fn{i, u, b}} : Maybe<&2, Nb.Slot>};
     funcs.get(Lk.Obj.bodies(rt), u, i, 0n, fr, s, b, fn))) : {List.get(&2, Nb.Slot, Nb.Parts.slots(W.All(deep, l)), u) == Some{Nb.Slot.fn{i, u, b}} : Maybe<&2, Nb.Slot>}}
  +lt = {(%P.len(W.All(deep, l)) : {Nat.is_lt(u, _) == True{} : Bool}; get.lt(Nb.Slot, Nb.Parts.slots(W.All(deep, l)), u, Nb.Slot.fn{i, u, b}, at)) : {Nat.is_lt(u, P.Total(W.All(deep, l))) == True{} : Bool}}
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(u)), u, U321.to.from(u, N.fits.le(32n, u, P.Total(W.All(deep, l)), K.lt.weak(u, P.Total(W.All(deep, l)), lt), f))) : {List.get(&2, Nb.Slot, Nb.Parts.slots(W.All(deep, l)), _) == Some{Nb.Slot.fn{i, u, b}} : Maybe<&2, Nb.Slot>}
  at

# a home has at most as many functions as all homes
def count.le(g: G.Reg(), +h: Nt.Home, +o: Ob.Obj, e: {G.Get(g, h) == Some{o} : G.Obj()}) -> {Nat.is_le(Lk.Obj.count(o), St.Count(g)) == True{} : Bool}:
  match g:
    case Nil{}:
      K.ff({Nat.is_le(Lk.Obj.count(o), 0n) == True{} : Bool}, Equal.cong(G.Obj(), Bool, m => Maybe.is_some(&2, Ob.Obj, m), None{}, Some{o}, e))
    case Con{Nb.Part{+i, +p}, +rest}:
      By.cmp(G.cmp(G.Key(h), Nb.Part{i, p}), c => @e2: {G.Its(Lk.Sorted.find.if(Nb.Part, c, Nb.Part{i, p}, u => Lk.Sorted.find(~Nb.Part, ~G.cmp, rest, G.Key(h)))) == Some{o} : G.Obj()} -> {Nat.is_le(Lk.Obj.count(o), Nat.add(Lk.Obj.count(p), St.Count(rest))) == True{} : Bool}, e2 => K.ff({Nat.is_le(Lk.Obj.count(o), Nat.add(Lk.Obj.count(p), St.Count(rest))) == True{} : Bool}, Equal.cong(G.Obj(), Bool, m2 => Maybe.is_some(&2, Ob.Obj, m2), None{}, Some{o}, e2)), e2 => (%K.some.inj(Ob.Obj, p, o, e2) : {Nat.is_le(Lk.Obj.count(_), Nat.add(Lk.Obj.count(p), St.Count(rest))) == True{} : Bool}; K.le.add(Lk.Obj.count(p), St.Count(rest))), e2 => K.le.trans(Lk.Obj.count(o), St.Count(rest), Nat.add(Lk.Obj.count(p), St.Count(rest)), count.le(rest, h, o, e2), (%K.add.comm(St.Count(rest), Lk.Obj.count(p)) : {Nat.is_le(St.Count(rest), _) == True{} : Bool}; K.le.add(St.Count(rest), Lk.Obj.count(p)))))(e)

# so the number of a function in its home is small
def number.small(-deep: Nat, +l: Lk.Linked, +g: G.Reg(), +i: Nt.Home, +o: Ob.Obj, +u: Nat, +b: Ob.Body, +fits: {Lk.Linked.fits(l) == True{} : Bool}, +h: St.Paged(deep, g, l), +e: {G.Get(g, i) == Some{o} : G.Obj()}, +fn: {List.get(&2, Ob.Body, Lk.Obj.bodies(o), u) == Some{b} : Maybe<&2, Ob.Body>}) -> {N.fits(32n, 1n+u) == True{} : Bool}:
  (ec, _) = h
  +c = Lk.Linked.count(l)
  +lt = {(%E.count.len(o) : {Nat.is_lt(u, _) == True{} : Bool}; get.lt(Ob.Body, Lk.Obj.bodies(o), u, b, fn)) : {Nat.is_lt(u, Lk.Obj.count(o)) == True{} : Bool}}
  fits.more(1n+u, N.fits.le(27n, 1n+u, c, K.le.trans(1n+u, Lk.Obj.count(o), c, K.lt.le(u, Lk.Obj.count(o), lt), (%Equal.sym(Nat, c, St.Count(g), ec) : {Nat.is_le(Lk.Obj.count(o), _) == True{} : Bool}; count.le(g, i, o, e))), Fi.fits.count(l, fits)))

# FACT: the function u of a home of ps is at the number of its first slot
def home.at(+deep: Nat, +l: Lk.Linked, +dp: Hs.Deep(deep), +rt: Ob.Obj, +ps: Kn.Homes(), +new: {Nb.Parts.are_new(ps, [Nb.Part{Nt.Home.rt{}, rt}]) == True{} : Bool}, +e: {Lk.Linked.runtime(l) == rt : Ob.Obj}, +h: St.Paged(deep, St.Homes.of(ps), l), +w: W.Fits(deep, l), +fits: {Lk.Linked.fits(l) == True{} : Bool}, +i: Nt.Home, +o: Ob.Obj, +u: Nat, +b: Ob.Body,
  +find: {Nb.Parts.find(ps, i) == Some{o} : G.Obj()}, +fn: {List.get(&2, Ob.Body, Lk.Obj.bodies(o), u) == Some{b} : Maybe<&2, Ob.Body>}) ->
  {List.get(&2, Nb.Slot, Nb.Parts.slots(W.All(deep, l)), U32.to_nat(Maybe.default(&2, U32, St.Parts.where(W.All(deep, l), F.Fn(i, u, b)), 0))) == Some{Nb.Slot.fn{i, u, b}} : Maybe<&2, Nb.Slot>}:
  (_, (+good, _)) = h
  +qs = {Con{Nb.Part{Nt.Home.rt{}, rt}, ps} : Kn.Homes()}
  +g = St.Homes.of(ps)
  +z = F.Fn(i, u, b)
  +known = {(o, (Kn.find.rest(i, rt, ps, o, new, find), fn)) : Kn.Known(qs, z)}
  +now = {(%Equal.sym(G.Obj(), G.Get(g, i), Nb.Parts.find(ps, i), Nw.get(ps, rt, i, new)) : {E.Of(_, i, u) == Some{z} : E.One()}; (%Equal.sym(G.Obj(), Nb.Parts.find(ps, i), Some{o}, find) : {E.Of(_, i, u) == Some{z} : E.One()};
    (%Equal.sym(Maybe<&2, Ob.Body>, List.get(&2, Ob.Body, Lk.Obj.bodies(o), u), Some{b}, fn) : {E.Its(i, u, _) == Some{z} : E.One()}; {==}))) : {St.Fun(g, i, u) == Some{z} : E.One()}}
  {\{Tuple: +k => \{Tuple: e2 => \{Tuple: +lt => g2 => (%Equal.sym(Maybe<&2, U32>, St.Parts.where(W.All(deep, l), z), Some{L.U(k)}, e2) : {List.get(&2, Nb.Slot, Nb.Parts.slots(W.All(deep, l)), U32.to_nat(Maybe.default(&2, U32, _, 0))) == Some{Nb.Slot.fn{F.H(z), F.U(z), F.B(z)}} : Maybe<&2, Nb.Slot>}; %Equal.sym(Nat, U32.to_nat(U32.from_nat(k)), k, U321.to.from(k, N.fits.le(32n, k, P.Total(W.All(deep, l)), K.lt.weak(k, P.Total(W.All(deep, l)), lt), total.fits(deep, l, dp, good, w, fits)))) : {List.get(&2, Nb.Slot, Nb.Parts.slots(W.All(deep, l)), _) == Some{Nb.Slot.fn{F.H(z), F.U(z), F.B(z)}} : Maybe<&2, Nb.Slot>}; g2); \{}}; \{}}; \{}} : @t2: At.There(St.Parts.where(W.All(deep, l), z), 0n, P.Total(W.All(deep, l)), Nb.Parts.slots(W.All(deep, l)), z) -> {List.get(&2, Nb.Slot, Nb.Parts.slots(W.All(deep, l)), U32.to_nat(Maybe.default(&2, U32, St.Parts.where(W.All(deep, l), z), 0))) == Some{Nb.Slot.fn{F.H(z), F.U(z), F.B(z)}} : Maybe<&2, Nb.Slot>}}(At.there(deep, g, l, dp, h, w, qs, At.all.known(deep, l, rt, ps, new, e, h), z, known, Pg.now.of(z, g, now)))

# The laws
# --------

def slots.is(+l: Lk.Linked) -> {Nb.Parts.slots(W.All(Lk.Pages.depth(), l)) == Nb.Linked.slots(l) : L.Ns()}:
  {==}

def where.is(+l: Lk.Linked, +z: Lk.Func) -> {Maybe.default(&2, U32, St.Parts.where(W.All(Lk.Pages.depth(), l), z), 0) == St.Where(l, z) : U32}:
  {==}

def number(+h: Nt.Home, +rt: Ob.Obj, +ps: Kn.Homes(), +new: {Nb.Parts.are_new(ps, [Nb.Part{Nt.Home.rt{}, rt}]) == True{} : Bool}, +fits: {Lk.Linked.fits(Nb.Parts.linked(rt, ps)) == True{} : Bool}, +o: Ob.Obj, +u: Nat, +b: Ob.Body, there: {Nb.Parts.find(Con{Nb.Part{Nt.Home.rt{}, rt}, ps}, h) == Some{o} : G.Obj()}, +fn: {List.get(&2, Ob.Body, Lk.Obj.bodies(o), u) == Some{b} : Maybe<&2, Ob.Body>}) ->
  {List.get(&2, Nb.Slot, Nb.Linked.slots(Nb.Parts.linked(rt, ps)), U32.to_nat(Nb.Num.fn(Nb.Parts.linked(rt, ps), h, u))) == Some{Nb.Slot.fn{h, u, b}} : Maybe<&2, Nb.Slot>}:
  match h:
    case Nt.Home.rt{}:
      %slots.is(Nb.Parts.linked(rt, ps)) : {List.get(&2, Nb.Slot, _, U32.to_nat(U32.from_nat(u))) == Some{Nb.Slot.fn{Nt.Home.rt{}, u, b}} : Maybe<&2, Nb.Slot>}
      runtime.at(Lk.Pages.depth(), Nb.Parts.linked(rt, ps), Hs.deep(), St.Homes.of(ps), rt, Kn.runtime.is(rt, ps), Nw.paged(rt, ps, new, fits), W.few(Nb.Parts.linked(rt, ps), fits), fits, u, b, (%Equal.sym(Ob.Obj, rt, o, K.some.inj(Ob.Obj, rt, o, there)) : {List.get(&2, Ob.Body, Lk.Obj.bodies(_), u) == Some{b} : Maybe<&2, Ob.Body>}; fn))
    case Nt.Home.def{+s, +k}:
      +p = Nw.paged(rt, ps, new, fits)
      +find = {there : {Nb.Parts.find(ps, h) == Some{o} : G.Obj()}}
      %slots.is(Nb.Parts.linked(rt, ps)) : {List.get(&2, Nb.Slot, _, U32.to_nat(Nb.Num.fn(Nb.Parts.linked(rt, ps), h, u))) == Some{Nb.Slot.fn{h, u, b}} : Maybe<&2, Nb.Slot>}
      %Equal.sym(U32, Nb.Num.fn(Nb.Parts.linked(rt, ps), h, u), St.Where(Nb.Parts.linked(rt, ps), F.Fn(h, u, b)), Me.parts.number(rt, ps, h, u, b, new, fits, {==}, number.small(Lk.Pages.depth(), Nb.Parts.linked(rt, ps), St.Homes.of(ps), h, o, u, b, fits, p, (%Equal.sym(G.Obj(), G.Get(St.Homes.of(ps), h), Nb.Parts.find(ps, h), Nw.get(ps, rt, h, new)) : {_ == Some{o} : G.Obj()}; find), fn))) : {List.get(&2, Nb.Slot, Nb.Parts.slots(W.All(Lk.Pages.depth(), Nb.Parts.linked(rt, ps))), U32.to_nat(_)) == Some{Nb.Slot.fn{h, u, b}} : Maybe<&2, Nb.Slot>}
      %where.is(Nb.Parts.linked(rt, ps), F.Fn(h, u, b)) : {List.get(&2, Nb.Slot, Nb.Parts.slots(W.All(Lk.Pages.depth(), Nb.Parts.linked(rt, ps))), U32.to_nat(_)) == Some{Nb.Slot.fn{h, u, b}} : Maybe<&2, Nb.Slot>}
      home.at(Lk.Pages.depth(), Nb.Parts.linked(rt, ps), Hs.deep(), rt, ps, new, Kn.runtime.is(rt, ps), p, W.few(Nb.Parts.linked(rt, ps), fits), fits, h, o, u, b, find, fn)

# one slot has one function
def Slot.home(m: Maybe<&2, Nb.Slot>) -> Nt.Home:
  match m:
    case Some{Nb.Slot.fn{h, _, _}}:
      h
    case _:
      Nt.Home.rt{}

def Slot.number(m: Maybe<&2, Nb.Slot>) -> Nat:
  match m:
    case Some{Nb.Slot.fn{_, u, _}}:
      u
    case _:
      0n

def one.slot(+ns: L.Ns(), +x: U32, +y: U32, +h: Nt.Home, +i: Nt.Home, +u: Nat, +v: Nat, +b: Ob.Body, +c: Ob.Body, e: {List.get(&2, Nb.Slot, ns, U32.to_nat(x)) == Some{Nb.Slot.fn{h, u, b}} : Maybe<&2, Nb.Slot>}, f: {List.get(&2, Nb.Slot, ns, U32.to_nat(y)) == Some{Nb.Slot.fn{i, v, c}} : Maybe<&2, Nb.Slot>}, s: {x == y : U32}) -> {h == i : Nt.Home} & {u == v : Nat}:
  +q = {Equal.trans(Maybe<&2, Nb.Slot>, Some{Nb.Slot.fn{h, u, b}}, List.get(&2, Nb.Slot, ns, U32.to_nat(x)), Some{Nb.Slot.fn{i, v, c}}, Equal.sym(Maybe<&2, Nb.Slot>, List.get(&2, Nb.Slot, ns, U32.to_nat(x)), Some{Nb.Slot.fn{h, u, b}}, e),
    (%Equal.sym(U32, x, y, s) : {List.get(&2, Nb.Slot, ns, U32.to_nat(_)) == Some{Nb.Slot.fn{i, v, c}} : Maybe<&2, Nb.Slot>}; f)) : {Some{Nb.Slot.fn{h, u, b}} == Some{Nb.Slot.fn{i, v, c}} : Maybe<&2, Nb.Slot>}}
  (Equal.cong(Maybe<&2, Nb.Slot>, Nt.Home, m => Slot.home(m), Some{Nb.Slot.fn{h, u, b}}, Some{Nb.Slot.fn{i, v, c}}, q), Equal.cong(Maybe<&2, Nb.Slot>, Nat, m => Slot.number(m), Some{Nb.Slot.fn{h, u, b}}, Some{Nb.Slot.fn{i, v, c}}, q))

# LAW: a function is in the module at its number
def Nb.a_function_is_at_its_number(rt, ps, new, fits, h, o, u, b, there, fn):
  number(h, rt, ps, new, fits, o, u, b, there, fn)

# LAW: two functions with one number are one function
def Nb.two_functions_have_two_numbers(rt, ps, new, fits, h, i, o, p, u, v, b, c, has_h, has_i, has_u, has_v, same):
  +n = {new : {Nb.Parts.are_new(ps, [Nb.Part{Nt.Home.rt{}, rt}]) == True{} : Bool}}
  +f = {fits : {Lk.Linked.fits(Nb.Parts.linked(rt, ps)) == True{} : Bool}}
  one.slot(Nb.Linked.slots(Nb.Parts.linked(rt, ps)), Nb.Num.fn(Nb.Parts.linked(rt, ps), h, u), Nb.Num.fn(Nb.Parts.linked(rt, ps), i, v), h, i, u, v, b, c, number(h, rt, ps, n, f, o, u, b, has_h, has_u), number(i, rt, ps, n, f, p, v, c, has_i, has_v), same)
