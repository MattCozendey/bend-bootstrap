# Link: the numbers of a program
# ==============================
#
# After a step each function has the number of the slot where it is (step.num), and each
# home its object (step.obj). For a program from nothing: parts.number and member.obj.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../impl.bend as Lk
import ../../../shared/homes.bend as Hm
import ../numbers.bend as Nb
import ./num_func.bend as F
import ../../../shared/proofs/registry.bend as G
import ./num_edit.bend as E
import ./num_tree.bend as R
import ./num_hash.bend as Hs
import ./num_cells.bend as C
import ./num_mem.bend as Me
import ./num_rel.bend as Re
import ./num_where.bend as W
import ./num_old.bend as Ol
import ./num_count.bend as Co
import ./num_total.bend as To
import ./num_tiles.bend as Ti
import ./num_puts.bend as Pu
import ./num_pages.bend as Pa
import ./num_state.bend as St
import ./num_made.bend as Mk
import ./num_step.bend as Sp
import ./num_first.bend as Fi
import ./num_new.bend as Ne
import ../../../shared/parts.bend as Pt
import ../../../shared/backend.bend as Be
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../shared/proofs/turns.bend as Tu

# The number of a function in a program
# -------------------------------------

# w: its pages; y: its layout; b: how many pages there are
def Spot(+deep: Nat, +w: Lk.Pages, +y: Lk.Layout, +b: U32, +z: Lk.Func) -> Re.Where():
  E.First(U32, W.TAt(deep, w, 0, y, z), Re.At(Pu.Over(w), Lk.Layout.at(y, b), z))

def Nums(+deep: Nat, +l: Lk.Linked, +z: Lk.Func) -> Re.Where():
  Spot(deep, Lk.Linked.pages(l), Lk.Linked.layout(l), Lk.Linked.width(l), z)

def Number(m: Re.Where()) -> U32:
  Maybe.default(&2, U32, m, 0)

def Tot2(+deep: Nat, +w: Lk.Pages, +z: Lk.Func) -> Nat:
  Nat.add(W.TTimes(deep, w, z), C.Slots.times(Pu.Over(w), z))

# in the slots of all parts a function of the program is once, any other one is not
def tot(+deep: Nat, +g: G.Reg(Ob.Obj), +b: U32, +y: Lk.Layout, +w: Lk.Pages, +h: Nt.Home, +u: Nat, +c0: Ob.Body, +dp: Hs.Deep(deep), +r: Pa.Right(deep, g, b, y, w)) -> {Tot2(deep, w, F.Fn(h, u, c0)) == C.One(St.Fun(g, h, u)) : Nat}:
  %Equal.sym(Nat, C.Slots.times(Pu.Over(w), F.Fn(h, u, c0)), C.Fns.times(Ti.Plain(w), F.Fn(h, u, c0)), Pu.over.times(deep, w, U32.to_nat(b), y, F.Fn(h, u, c0), Pa.right.good(deep, g, b, y, w, r))) :
    {Nat.add(W.TTimes(deep, w, F.Fn(h, u, c0)), _) == C.One(St.Fun(g, h, u)) : Nat}
  To.total(deep, g, b, y, w, h, u, c0, dp, r)

def one.le(m: E.One()) -> {Nat.is_le(C.One(m), 1n) == True{} : Bool}:
  match m:
    case Some{_}:
      {==}
    case None{}:
      {==}

def tot.le(+deep: Nat, +g: G.Reg(Ob.Obj), +b: U32, +y: Lk.Layout, +w: Lk.Pages, +h: Nt.Home, +u: Nat, +c0: Ob.Body, +dp: Hs.Deep(deep), +r: Pa.Right(deep, g, b, y, w)) -> {Nat.is_le(Tot2(deep, w, F.Fn(h, u, c0)), 1n) == True{} : Bool}:
  %Equal.sym(Nat, Tot2(deep, w, F.Fn(h, u, c0)), C.One(St.Fun(g, h, u)), tot(deep, g, b, y, w, h, u, c0, dp, r)) : {Nat.is_le(_, 1n) == True{} : Bool}
  one.le(St.Fun(g, h, u))

def one.none(m: E.One(), h: {C.One(m) == 0n : Nat}) -> {m == None{} : E.One()}:
  match m:
    case Some{+f}:
      K.zero.succ({Some{f} == None{} : E.One()}, 0n, Equal.sym(Nat, 1n, 0n, h))
    case None{}:
      {==}

# FACT: a function without a number is not in the program
def spot.none(+deep: Nat, +g: G.Reg(Ob.Obj), +b: U32, +y: Lk.Layout, +v: Lk.Layout, +w: Lk.Pages, +h: Nt.Home, +u: Nat, +c0: Ob.Body, +dp: Hs.Deep(deep), +r: Pa.Right(deep, g, b, y, w), +e: {Spot(deep, w, v, b, F.Fn(h, u, c0)) == None{} : Re.Where()}) -> {St.Fun(g, h, u) == None{} : E.One()}:
  +n = Pu.first.none(W.TAt(deep, w, 0, v, F.Fn(h, u, c0)), Re.At(Pu.Over(w), Lk.Layout.at(v, b), F.Fn(h, u, c0)), e)
  one.none(St.Fun(g, h, u), (%tot(deep, g, b, y, w, h, u, c0, dp, r) : {_ == 0n : Nat};
    %Equal.sym(Nat, W.TTimes(deep, w, F.Fn(h, u, c0)), 0n, Pu.tat.zero(deep, w, 0, v, F.Fn(h, u, c0), K.p2.fst({W.TAt(deep, w, 0, v, F.Fn(h, u, c0)) == None{} : Re.Where()}, {Re.At(Pu.Over(w), Lk.Layout.at(v, b), F.Fn(h, u, c0)) == None{} : Re.Where()}, n))) :
      {Nat.add(_, C.Slots.times(Pu.Over(w), F.Fn(h, u, c0))) == 0n : Nat};
    Pu.at.zero(Pu.Over(w), Lk.Layout.at(v, b), F.Fn(h, u, c0), K.p2.snd({W.TAt(deep, w, 0, v, F.Fn(h, u, c0)) == None{} : Re.Where()}, {Re.At(Pu.Over(w), Lk.Layout.at(v, b), F.Fn(h, u, c0)) == None{} : Re.Where()}, n))))

# FACT: and the other way round, for any layout v
def none.spot(+deep: Nat, +g: G.Reg(Ob.Obj), +b: U32, +y: Lk.Layout, +v: Lk.Layout, +w: Lk.Pages, +h: Nt.Home, +u: Nat, +c0: Ob.Body, +dp: Hs.Deep(deep), +r: Pa.Right(deep, g, b, y, w), +e: {St.Fun(g, h, u) == None{} : E.One()}) -> {Spot(deep, w, v, b, F.Fn(h, u, c0)) == None{} : Re.Where()}:
  +z = F.Fn(h, u, c0)
  +t = {(%e : {Tot2(deep, w, F.Fn(h, u, c0)) == C.One(_) : Nat}; tot(deep, g, b, y, w, h, u, c0, dp, r)) : {Tot2(deep, w, F.Fn(h, u, c0)) == 0n : Nat}}
  %Equal.sym(Re.Where(), W.TAt(deep, w, 0, v, F.Fn(h, u, c0)), None{}, W.tat.none(deep, w, 0, v, F.Fn(h, u, c0), W.add.zero.l(W.TTimes(deep, w, F.Fn(h, u, c0)), C.Slots.times(Pu.Over(w), F.Fn(h, u, c0)), t))) :
    {E.First(U32, _, Re.At(Pu.Over(w), Lk.Layout.at(v, b), F.Fn(h, u, c0))) == None{} : Re.Where()}
  Re.at.none(Pu.Over(w), Lk.Layout.at(v, b), F.Fn(h, u, c0), W.add.zero.r(W.TTimes(deep, w, F.Fn(h, u, c0)), C.Slots.times(Pu.Over(w), F.Fn(h, u, c0)), t))

# The part of the functions without a place
# -----------------------------------------

def over.if(b: Bool, +j: U32, +i: U32, +ss: Re.Slots(), +k: U32, +x: U32, +ts: Re.Slots(), +z: Lk.Func, e: {Bool.and(Bool.not(U32.is_zero(i)), Bool.and(U32.is_eq(j, k), U32.is_eq(i, x))) == b : Bool}, +ho: Re.Few(ss, z), +hn: Re.Few(ts, z)) ->
  Re.Rel(Me.Last(Re.Puts(Lk.Slots.or(Lk.Part.old.if(b, ss)), ts, x), z), Re.At(ts, x, z), Re.At(ss, i, z)):
  match b:
    case True{}:
      %Equal.sym(U32, i, x, Q.eq.of(i, x, K.and.r(U32.is_eq(j, k), U32.is_eq(i, x), K.and.r(Bool.not(U32.is_zero(i)), Bool.and(U32.is_eq(j, k), U32.is_eq(i, x)), e)))) :
        Re.Rel(Me.Last(Re.Puts(ss, ts, x), z), Re.At(ts, x, z), Re.At(ss, _, z))
      Re.pair(ss, ts, x, z, ho, hn)
    case False{}:
      Re.rel.any(Me.Last(Re.Puts(Nil{}, ts, x), z), Re.At(ts, x, z), Re.At(ss, i, z), Re.pair(Nil{}, ts, x, z, {==}, hn))

def Start(p: Lk.Part) -> U32:
  match p:
    case Lk.Part{_, i, _}:
      i

def over.rel(p: Lk.Part, q: Lk.Part, +z: Lk.Func, ho: Re.Few(Lk.Part.slots(p), z), hn: Re.Few(Lk.Part.slots(q), z)) -> Re.Rel(Me.Last(Lk.Part.puts(p, q, Nil{}), z), Re.At(Lk.Part.slots(q), Start(q), z), Re.At(Lk.Part.slots(p), Start(p), z)):
  match p q:
    case Lk.Part{+j, +i, +ss} Lk.Part{+k, +x, +ts}:
      over.if(Bool.and(Bool.not(U32.is_zero(i)), Bool.and(U32.is_eq(j, k), U32.is_eq(i, x))), j, i, ss, k, x, ts, z, {==}, ho, hn)

# Layouts
# -------

def fun.zero(+g: G.Reg(Ob.Obj), +h: Nt.Home, +u: Nat, e: {St.Count(g) == 0n : Nat}) -> {St.Fun(g, h, u) == None{} : E.One()}:
  E.of.past(G.Get(Ob.Obj, g, h), h, u, K.le.trans(Lk.Maybe.count(G.Get(Ob.Obj, g, h)), 0n, u, (%e : {Nat.is_le(Lk.Maybe.count(G.Get(Ob.Obj, g, h)), _) == True{} : Bool}; Ol.count.le(g, h)), K.le.of_zero(u)))

# the pages of before have the same numbers in the layout of after
def turn(b: Bool, +deep: Nat, +g: G.Reg(Ob.Obj), +n: Nat, +y: Lk.Layout, +v: Lk.Layout, +w: Lk.Pages, +h: Nt.Home, +u: Nat, +c0: Ob.Body, +dp: Hs.Deep(deep), +r: Pa.Right(deep, g, Sp.Wide(n), y, w), en: {n == St.Count(g) : Nat}, eb: {Nat.is_eq(n, 0n) == b : Bool}, st: {Bool.or(b, Lk.Layout.is_eq(y, v)) == True{} : Bool}) ->
  {W.TAt(deep, w, 0, y, F.Fn(h, u, c0)) == W.TAt(deep, w, 0, v, F.Fn(h, u, c0)) : Re.Where()}:
  match b:
    case True{}:
      +z = F.Fn(h, u, c0)
      +e = fun.zero(g, h, u, Equal.trans(Nat, St.Count(g), n, 0n, Equal.sym(Nat, n, St.Count(g), en), K.eq.nat(n, 0n, eb)))
      +t = {(%e : {Tot2(deep, w, F.Fn(h, u, c0)) == C.One(_) : Nat}; tot(deep, g, Sp.Wide(n), y, w, h, u, c0, dp, r)) : {Tot2(deep, w, F.Fn(h, u, c0)) == 0n : Nat}}
      +q = W.add.zero.l(W.TTimes(deep, w, F.Fn(h, u, c0)), C.Slots.times(Pu.Over(w), F.Fn(h, u, c0)), t)
      Equal.trans(Re.Where(), W.TAt(deep, w, 0, y, F.Fn(h, u, c0)), None{}, W.TAt(deep, w, 0, v, F.Fn(h, u, c0)), W.tat.none(deep, w, 0, y, F.Fn(h, u, c0), q), Equal.sym(Re.Where(), W.TAt(deep, w, 0, v, F.Fn(h, u, c0)), None{}, W.tat.none(deep, w, 0, v, F.Fn(h, u, c0), q)))
    case False{}:
      %Sp.layout.eq(y, v, st) : {W.TAt(deep, w, 0, y, F.Fn(h, u, c0)) == W.TAt(deep, w, 0, _, F.Fn(h, u, c0)) : Re.Where()}
      {==}

# The numbers that a step gives
# -----------------------------

# j, k: the places of the parts of the functions without a place
def Given(+deep: Nat, +w: Lk.Pages, +cs: Lk.Changes, +y: Lk.Layout, +v: Lk.Layout, +b: U32, +c: U32, +j: U32, +k: U32) -> List<&2, Lk.Put>:
  +x = Lk.Pages.change(deep, w, cs, U32.to_nat(c), 0, v, deep)
  Lk.Pages.puts(deep, w, x, cs, 0, v, Lk.Part.puts(Lk.Part{j, Lk.Layout.at(y, b), Pu.Over(w)}, Lk.Part{k, Lk.Layout.at(v, c), Pu.Over(x)}, Nil{}))

# FACT: they say where each function is, or it is where it was
def given.rel(+deep: Nat, +w: Lk.Pages, +cs: Lk.Changes, +y: Lk.Layout, +v: Lk.Layout, +b: U32, +c: U32, +j: U32, +k: U32, +z: Lk.Func, et: {W.TAt(deep, w, 0, y, z) == W.TAt(deep, w, 0, v, z) : Re.Where()},
  +ho: {Nat.is_le(Tot2(deep, w, z), 1n) == True{} : Bool}, +hn: {Nat.is_le(Tot2(deep, Lk.Pages.change(deep, w, cs, U32.to_nat(c), 0, v, deep), z), 1n) == True{} : Bool}) ->
  Re.Rel(Me.Last(Given(deep, w, cs, y, v, b, c, j, k), z), Spot(deep, Lk.Pages.change(deep, w, cs, U32.to_nat(c), 0, v, deep), v, c, z), Spot(deep, w, y, b, z)):
  +x = Lk.Pages.change(deep, w, cs, U32.to_nat(c), 0, v, deep)
  +p = {Lk.Part{j, Lk.Layout.at(y, b), Pu.Over(w)} : Lk.Part}
  +q = {Lk.Part{k, Lk.Layout.at(v, c), Pu.Over(x)} : Lk.Part}
  +r = Lk.Part.puts(p, q, Nil{})
  %Equal.sym(Re.Where(), Me.Last(Given(deep, w, cs, y, v, b, c, j, k), z), E.First(U32, Me.Last(r, z), Me.Last(Lk.Pages.puts(deep, w, x, cs, 0, v, Nil{}), z)), W.tree.app(deep, w, x, cs, 0, v, r, z)) : Re.Rel(_, Spot(deep, x, v, c, z), Spot(deep, w, y, b, z))
  Re.both(Me.Last(Lk.Pages.puts(deep, w, x, cs, 0, v, Nil{}), z), Me.Last(r, z), W.TAt(deep, x, 0, v, z), Re.At(Pu.Over(x), Lk.Layout.at(v, c), z), W.TAt(deep, w, 0, y, z), Re.At(Pu.Over(w), Lk.Layout.at(y, b), z),
    (%Equal.sym(Re.Where(), W.TAt(deep, w, 0, y, z), W.TAt(deep, w, 0, v, z), et) : Re.Rel(Me.Last(Lk.Pages.puts(deep, w, x, cs, 0, v, Nil{}), z), W.TAt(deep, x, 0, v, z), _);
     W.tree.rel(deep, w, cs, U32.to_nat(c), 0, v, deep, z, W.le.l(W.TTimes(deep, w, z), C.Slots.times(Pu.Over(w), z), ho), W.le.l(W.TTimes(deep, x, z), C.Slots.times(Pu.Over(x), z), hn))),
    over.rel(p, q, z, W.le.r(W.TTimes(deep, w, z), C.Slots.times(Pu.Over(w), z), ho), W.le.r(W.TTimes(deep, x, z), C.Slots.times(Pu.Over(x), z), hn)),
    W.once.of(W.TTimes(deep, x, z), C.Slots.times(Pu.Over(x), z), W.TAt(deep, x, 0, v, z), Re.At(Pu.Over(x), Lk.Layout.at(v, c), z), g => W.tat.none(deep, x, 0, v, z, g), g => Re.at.none(Pu.Over(x), Lk.Layout.at(v, c), z, g), hn),
    W.once.of(W.TTimes(deep, w, z), C.Slots.times(Pu.Over(w), z), W.TAt(deep, w, 0, y, z), Re.At(Pu.Over(w), Lk.Layout.at(y, b), z), g => W.tat.none(deep, w, 0, y, z, g), g => Re.at.none(Pu.Over(w), Lk.Layout.at(y, b), z, g), ho))

# The numbers after a step
# ------------------------

def of.home(p: Maybe<&2, Ob.Obj>, +h: Nt.Home, +u: Nat, l: Re.Where(), +n: U32, i: Ol.Is(E.Of(p, h, u))) -> {Me.Got(p, l, n) == Maybe.default(&2, U32, l, n) : U32}:
  match p:
    case Some{_}:
      {==}
    case None{}:
      K.ff({n == Maybe.default(&2, U32, l, n) : U32}, i)

def some.is(m: E.One(), h: {m == None{} : E.One()} -> {True{} == False{} : Bool}) -> Ol.Is(m):
  match m:
    case Some{_}:
      {==}
    case None{}:
      K.ft({False{} == True{} : Bool}, h({==}))

# p: the object of the home; l: the new number; n: the one of before
def close.some(l: Re.Where(), +m: U32, +o: Re.Where(), +p: Maybe<&2, Ob.Obj>, +h: Nt.Home, +u: Nat, +n: U32, r: Re.Rel(l, Some{m}, o), +i: Ol.Is(E.Of(p, h, u)), e: {n == Number(o) : U32}) -> {Me.Got(p, l, n) == m : U32}:
  match l:
    case Some{+k}:
      Equal.trans(U32, Me.Got(p, Some{k}, n), k, m, of.home(p, h, u, Some{k}, n, i), Equal.sym(U32, m, k, K.some.inj(U32, m, k, r)))
    case None{}:
      Equal.trans(U32, Me.Got(p, None{}, n), n, m, of.home(p, h, u, None{}, n, i), Equal.trans(U32, n, Number(o), m, e, Equal.cong(Re.Where(), U32, x => Number(x), o, Some{m}, r)))

def close.none(l: Re.Where(), +o: Re.Where(), +p: Maybe<&2, Ob.Obj>, +n: U32, r: Re.Rel(l, None{}, o), e: {n == 0 : U32}) -> {Me.Got(p, l, n) == 0 : U32}:
  match l:
    case Some{+k}:
      K.none.some(U32, {Me.Got(p, Some{k}, n) == 0 : U32}, k, r)
    case None{}:
      Equal.trans(U32, Me.Got(p, None{}, n), n, 0, Me.got.none(p, n), e)

def part.fine(p: Lk.Part, +k: U32, +x: U32, +ts: Re.Slots(), h: Pu.Fine(ts)) -> Me.Fines(Lk.Part.puts(p, Lk.Part{k, x, ts}, Nil{})):
  match p:
    case Lk.Part{+j, +i, +ss}:
      Pu.slots.fine(Lk.Slots.or(Lk.Part.old(Lk.Part{j, i, ss}, Lk.Part{k, x, ts})), ts, x, Nil{}, h, Unit{})

# w2, w1: where the function is after the step and before it
def step.num.if(w2: Re.Where(), +l: Re.Where(), +w1: Re.Where(), +es: List<&2, Be.Edit<Ob.Obj>>, +g: G.Reg(Ob.Obj), +ms: Me.Members(), +h: Nt.Home, +u: Nat, +c0: Ob.Body, +d: Ol.Def(h), +hu: Ol.Fits(u), +gi: G.Is(Ob.Obj, g), +s: Ol.Small(g), +f: Tu.Fair(Ob.Obj, es, g),
  r: Re.Rel(l, w2, w1), old: {Me.Num(ms, h, u) == Number(w1) : U32},
  no: {w2 == None{} : Re.Where()} -> {St.Fun(G.Reg.edits(Ob.Obj, es, g), h, u) == None{} : E.One()}, yes: {St.Fun(G.Reg.edits(Ob.Obj, es, g), h, u) == None{} : E.One()} -> {w2 == None{} : Re.Where()}, was: {St.Fun(g, h, u) == None{} : E.One()} -> {w1 == None{} : Re.Where()}) ->
  {Me.Got(G.Get(Ob.Obj, G.Reg.edits(Ob.Obj, es, g), h), l, Me.Num(Ol.Now(es, ms), h, u)) == Number(w2) : U32}:
  match w2:
    case None{}:
      close.none(l, w1, G.Get(Ob.Obj, G.Reg.edits(Ob.Obj, es, g), h), Me.Num(Ol.Now(es, ms), h, u), r,
        Ol.old.goes(es, g, ms, h, u, c0, d, hu, gi, s, f, no({==}), e => Equal.trans(U32, Me.Num(ms, h, u), Number(w1), 0, old, Equal.cong(Re.Where(), U32, x => Number(x), w1, None{}, was(e)))))
    case Some{+m}:
      +i = some.is(St.Fun(G.Reg.edits(Ob.Obj, es, g), h, u), e => K.none.some(U32, {True{} == False{} : Bool}, m, Equal.sym(Re.Where(), Some{m}, None{}, yes(e))))
      close.some(l, m, w1, G.Get(Ob.Obj, G.Reg.edits(Ob.Obj, es, g), h), h, u, Me.Num(Ol.Now(es, ms), h, u), r, i,
        Equal.trans(U32, Me.Num(Ol.Now(es, ms), h, u), Me.Num(ms, h, u), Number(w1), Ol.old.stays(es, g, ms, h, u, c0, d, hu, gi, s, f, i), old))

def small.of(+g: G.Reg(Ob.Obj), +n: Nat, e: {n == St.Count(g) : Nat}, h: {N.fits(Nu.n27(), n) == True{} : Bool}) -> Ol.Small(g):
  %e : {N.fits(Nu.n27(), _) == True{} : Bool}
  h

# FACT: each function has the number of its slot after a step, when it had it before
def step.num(o: Lk.Linked, +deep: Nat, +rt: Ob.Obj, +es: List<&2, Be.Edit<Ob.Obj>>, +g: G.Reg(Ob.Obj), +h: Nt.Home, +u: Nat, +c0: Ob.Body, +dp: Hs.Deep(deep), +d: Ol.Def(h), +hu: Ol.Fits(u), +gi: G.Is(Ob.Obj, g), +fr: Tu.Fair(Ob.Obj, es, g), +st: {Mk.Starts(o, rt, es) == True{} : Bool}, +p: St.Paged(deep, g, o),
  +so: {N.fits(Nu.n27(), Lk.Linked.count(o)) == True{} : Bool}, +few: {N.fits(Nu.n27(), Lk.Linked.count(Lk.Linked.edited(o, rt, es))) == True{} : Bool},
  +oo: {Me.Its(Lk.Linked.members(o), h) == G.Get(Ob.Obj, g, h) : Maybe<&2, Ob.Obj>}, +on: {Me.Num(Lk.Linked.members(o), h, u) == Number(Nums(deep, o, F.Fn(h, u, c0))) : U32}) ->
  {Me.Num(Lk.Linked.members(Lk.Step.linked(Lk.Step.on(o, Lk.Linked.edited(o, rt, es), es, deep))), h, u) == Number(Nums(deep, Lk.Step.linked(Lk.Step.on(o, Lk.Linked.edited(o, rt, es), es, deep)), F.Fn(h, u, c0))) : U32}:
  match o:
    case Lk.Linked{+old, +ms, +ls, +n, +t}:
      +l = {Lk.Linked{old, ms, ls, n, t} : Lk.Linked}
      +m = Lk.Edits.count(es, n)
      +g2 = G.Reg.edits(Ob.Obj, es, g)
      +en = Sp.paged.count(deep, g, l, p)
      +em = Co.edits.count(es, g, n, gi, fr, en)
      +s1 = small.of(g, n, en, so)
      +s2 = small.of(g2, m, em, few)
      +b = Sp.Wide(n)
      +c = Sp.Wide(m)
      +y = Sp.layout.of(old, n)
      +v = Sp.layout.of(rt, m)
      +r1 = Sp.paged.right(deep, g, l, p)
      +rv = Sp.turned(deep, g, n, y, v, t, st, r1)
      +r2 = Pa.new.right(deep, g, b, c, v, t, es, dp, rv, gi, fr, Sp.room.of(St.Count(g2), m, em, few))
      +cs = Lk.Pages.changes(t, b, c, Lk.Edits.cuts(es), Lk.Edits.sets(es), deep)
      +x = Pa.New(deep, b, c, v, t, es)
      +ps = Given(deep, t, cs, y, v, b, c, U32.inc(b), U32.inc(c))
      +z = F.Fn(h, u, c0)
      +rl = given.rel(deep, t, cs, y, v, b, c, U32.inc(b), U32.inc(c), z, turn(Nat.is_eq(n, 0n), deep, g, n, y, v, t, h, u, c0, dp, r1, en, {==}, st), tot.le(deep, g, b, y, t, h, u, c0, dp, r1), tot.le(deep, g2, c, v, x, h, u, c0, dp, r2))
      +tf = Pu.tree.fine(deep, x, U32.to_nat(c), 0n, v, deep, g2, c, 0n, s2, Pa.right.good(deep, g2, c, v, x, r2), Pa.right.sound(deep, g2, c, v, x, r2))
      +fi = Pu.tree.puts(deep, t, x, cs, 0, v, Lk.Part.puts(Lk.Part{U32.inc(b), Lk.Layout.at(y, b), Pu.Over(t)}, Lk.Part{U32.inc(c), Lk.Layout.at(v, c), Pu.Over(x)}, Nil{}), tf,
        part.fine(Lk.Part{U32.inc(b), Lk.Layout.at(y, b), Pu.Over(t)}, U32.inc(c), Lk.Layout.at(v, c), Pu.Over(x), Pu.over.fine(deep, x, U32.to_nat(c), v, Pa.right.good(deep, g2, c, v, x, r2), tf)))
      Equal.trans(U32, Me.Num(Lk.Members.numbers(ps, Ol.Now(es, ms)), h, u), Me.Got(Me.Its(Ol.Now(es, ms), h), Me.Last(ps, z), Me.Num(Ol.Now(es, ms), h, u)), Number(Spot(deep, x, v, c, z)),
        Me.numbers.num(ps, Ol.Now(es, ms), h, u, c0, d, hu, fi),
        (%Equal.sym(Maybe<&2, Ob.Obj>, Me.Its(Ol.Now(es, ms), h), G.Get(Ob.Obj, g2, h), Ol.old.obj(es, g, ms, h, d, gi, s1, fr, oo)) : {Me.Got(_, Me.Last(ps, z), Me.Num(Ol.Now(es, ms), h, u)) == Number(Spot(deep, x, v, c, z)) : U32};
         step.num.if(Spot(deep, x, v, c, z), Me.Last(ps, z), Spot(deep, t, y, b, z), es, g, ms, h, u, c0, d, hu, gi, s1, fr, rl, on,
           e => spot.none(deep, g2, c, v, v, x, h, u, c0, dp, r2, e), e => none.spot(deep, g2, c, v, v, x, h, u, c0, dp, r2, e), e => none.spot(deep, g, b, y, y, t, h, u, c0, dp, r1, e))))

# Slots
# -----

def tat.nil(d: Nat, +a: U32, +y: Lk.Layout, +z: Lk.Func) -> {W.TAt(d, Lk.Pages.none{}, a, y, z) == None{} : Re.Where()}:
  match d:
    case 0n:
      {==}
    case 1n++e:
      %Equal.sym(Re.Where(), W.TAt(e, Lk.Pages.none{}, a, y, z), None{}, tat.nil(e, a, y, z)) : {E.First(U32, _, W.TAt(e, Lk.Pages.none{}, U32.add(a, U32.shln(1, e)), y, z)) == None{} : Re.Where()}
      tat.nil(e, U32.add(a, U32.shln(1, e)), y, z)

def Page.is(t: Lk.Pages) -> Bool:
  match t:
    case Lk.Pages.page{_, _}:
      True{}
    case _:
      False{}

def first.assoc(m: Re.Where(), -n: Re.Where(), -r: Re.Where()) -> {E.First(U32, m, E.First(U32, n, r)) == E.First(U32, E.First(U32, m, n), r) : Re.Where()}:
  match m:
    case Some{_}:
      {==}
    case None{}:
      {==}

# the parts of a tree, and then other ones
def parts.tree(d: Nat, t: Lk.Pages, +n: Nat, +p: Nat, +a: U32, +y: Lk.Layout, +v: Lk.Layout, +deep: Nat, +r: List<&2, Lk.Part>, +z: Lk.Func, g: R.Good(d, n, p, v, deep, t)) -> {St.Parts.where(Lk.Pages.parts(d, t, a, y, r), z) == E.First(U32, W.TAt(d, t, a, y, z), St.Parts.where(r, z)) : Re.Where()}:
  match d t:
    case 0n Lk.Pages.none{}:
      {==}
    case 0n Lk.Pages.page{_, _}:
      {==}
    case 0n Lk.Pages.node{_, _, _}:
      {==}
    case 1n++e Lk.Pages.none{}:
      %Equal.sym(Re.Where(), W.TAt(1n+e, Lk.Pages.none{}, a, y, z), None{}, tat.nil(1n+e, a, y, z)) : {St.Parts.where(r, z) == E.First(U32, _, St.Parts.where(r, z)) : Re.Where()}
      {==}
    case 1n++e Lk.Pages.page{+s, +q}:
      (e1, _) = g
      K.ft({St.Parts.where(Lk.Pages.parts(1n+e, Lk.Pages.page{s, q}, a, y, r), z) == E.First(U32, W.TAt(1n+e, Lk.Pages.page{s, q}, a, y, z), St.Parts.where(r, z)) : Re.Where()},
        Equal.cong(Lk.Pages, Bool, x => Page.is(x), Lk.Pages.page{s, q}, Lk.Pages.none{}, e1))
    case 1n++e Lk.Pages.node{_, +lo, +hi}:
      (_, g1) = g
      (gl, gh) = g1
      +b = U32.add(a, U32.shln(1, e))
      Equal.trans(Re.Where(), St.Parts.where(Lk.Pages.parts(e, lo, a, y, Lk.Pages.parts(e, hi, b, y, r)), z), E.First(U32, W.TAt(e, lo, a, y, z), St.Parts.where(Lk.Pages.parts(e, hi, b, y, r), z)),
        E.First(U32, E.First(U32, W.TAt(e, lo, a, y, z), W.TAt(e, hi, b, y, z)), St.Parts.where(r, z)),
        parts.tree(e, lo, n, p, a, y, v, deep, Lk.Pages.parts(e, hi, b, y, r), z, gl),
        (%Equal.sym(Re.Where(), St.Parts.where(Lk.Pages.parts(e, hi, b, y, r), z), E.First(U32, W.TAt(e, hi, b, y, z), St.Parts.where(r, z)), parts.tree(e, hi, Nat.sub(n, Lk.Pages.half(e)), Nat.add(p, R.Two(e)), b, y, v, deep, r, z, gh)) :
          {E.First(U32, W.TAt(e, lo, a, y, z), _) == E.First(U32, E.First(U32, W.TAt(e, lo, a, y, z), W.TAt(e, hi, b, y, z)), St.Parts.where(r, z)) : Re.Where()};
         first.assoc(W.TAt(e, lo, a, y, z), W.TAt(e, hi, b, y, z), St.Parts.where(r, z))))

# One step
# --------

# the puts of a step are functions of the program, each with a number that fits
def step.fine(+deep: Nat, +t: Lk.Pages, +b: U32, +c: U32, +y: Lk.Layout, +v: Lk.Layout, +es: List<&2, Be.Edit<Ob.Obj>>, +g2: G.Reg(Ob.Obj), +s2: Ol.Small(g2), +r2: Pa.Right(deep, g2, c, v, Pa.New(deep, b, c, v, t, es))) ->
  Me.Fines(Given(deep, t, Lk.Pages.changes(t, b, c, Lk.Edits.cuts(es), Lk.Edits.sets(es), deep), y, v, b, c, U32.inc(b), U32.inc(c))):
  +x = Pa.New(deep, b, c, v, t, es)
  +tf = Pu.tree.fine(deep, x, U32.to_nat(c), 0n, v, deep, g2, c, 0n, s2, Pa.right.good(deep, g2, c, v, x, r2), Pa.right.sound(deep, g2, c, v, x, r2))
  Pu.tree.puts(deep, t, x, Lk.Pages.changes(t, b, c, Lk.Edits.cuts(es), Lk.Edits.sets(es), deep), 0, v, Lk.Part.puts(Lk.Part{U32.inc(b), Lk.Layout.at(y, b), Pu.Over(t)}, Lk.Part{U32.inc(c), Lk.Layout.at(v, c), Pu.Over(x)}, Nil{}), tf,
    part.fine(Lk.Part{U32.inc(b), Lk.Layout.at(y, b), Pu.Over(t)}, U32.inc(c), Lk.Layout.at(v, c), Pu.Over(x), Pu.over.fine(deep, x, U32.to_nat(c), v, Pa.right.good(deep, g2, c, v, x, r2), tf)))

# FACT: each home has its object after a step, when it had it before
def step.obj(o: Lk.Linked, +deep: Nat, +rt: Ob.Obj, +es: List<&2, Be.Edit<Ob.Obj>>, +g: G.Reg(Ob.Obj), +h: Nt.Home, +dp: Hs.Deep(deep), +d: Ol.Def(h), +gi: G.Is(Ob.Obj, g), +fr: Tu.Fair(Ob.Obj, es, g), +st: {Mk.Starts(o, rt, es) == True{} : Bool}, +p: St.Paged(deep, g, o),
  +so: {N.fits(Nu.n27(), Lk.Linked.count(o)) == True{} : Bool}, +few: {N.fits(Nu.n27(), Lk.Linked.count(Lk.Linked.edited(o, rt, es))) == True{} : Bool}, +oo: {Me.Its(Lk.Linked.members(o), h) == G.Get(Ob.Obj, g, h) : Maybe<&2, Ob.Obj>}) ->
  {Me.Its(Lk.Linked.members(Lk.Step.linked(Lk.Step.on(o, Lk.Linked.edited(o, rt, es), es, deep))), h) == G.Get(Ob.Obj, G.Reg.edits(Ob.Obj, es, g), h) : Maybe<&2, Ob.Obj>}:
  match o:
    case Lk.Linked{+old, +ms, +ls, +n, +t}:
      +l = {Lk.Linked{old, ms, ls, n, t} : Lk.Linked}
      +m = Lk.Edits.count(es, n)
      +g2 = G.Reg.edits(Ob.Obj, es, g)
      +en = Sp.paged.count(deep, g, l, p)
      +em = Co.edits.count(es, g, n, gi, fr, en)
      +b = Sp.Wide(n)
      +c = Sp.Wide(m)
      +y = Sp.layout.of(old, n)
      +v = Sp.layout.of(rt, m)
      +rv = Sp.turned(deep, g, n, y, v, t, st, Sp.paged.right(deep, g, l, p))
      +r2 = Pa.new.right(deep, g, b, c, v, t, es, dp, rv, gi, fr, Sp.room.of(St.Count(g2), m, em, few))
      Equal.trans(Maybe<&2, Ob.Obj>, Me.Its(Lk.Members.numbers(Given(deep, t, Lk.Pages.changes(t, b, c, Lk.Edits.cuts(es), Lk.Edits.sets(es), deep), y, v, b, c, U32.inc(b), U32.inc(c)), Ol.Now(es, ms)), h), Me.Its(Ol.Now(es, ms), h), G.Get(Ob.Obj, g2, h),
        Me.numbers.obj(Given(deep, t, Lk.Pages.changes(t, b, c, Lk.Edits.cuts(es), Lk.Edits.sets(es), deep), y, v, b, c, U32.inc(b), U32.inc(c)), Ol.Now(es, ms), h, d, step.fine(deep, t, b, c, y, v, es, g2, small.of(g2, m, em, few), r2)),
        Ol.old.obj(es, g, ms, h, d, gi, small.of(g, n, en, so), fr, oo))

# The place of a function among the parts
# ---------------------------------------

def free.none(n: Nat, +i: U32, +z: Lk.Func) -> {St.Slots.where(Lk.Slots.free(n, Nil{}), i, z) == None{} : Re.Where()}:
  match n:
    case 0n:
      {==}
    case 1n++m:
      free.none(m, U32.inc(i), z)

# the runtime has no function of another home
def rt.none(bs: List<&2, Ob.Body>, +n: Nat, +m: Nat, +i: U32, +z: Lk.Func, +e: {Cmp.is_eq(Hm.Home.cmp(F.H(z), Nt.Home.rt{})) == False{} : Bool}) -> {St.Slots.where(Lk.Funcs.slots(F.Fns.of(bs, Nt.Home.rt{}, n, Nil{}), Lk.Slots.free(m, Nil{})), i, z) == None{} : Re.Where()}:
  match bs:
    case Nil{}:
      free.none(m, i, z)
    case Con{+b, +rest}:
      %Equal.sym(Bool, Cmp.is_eq(Lk.Func.cmp(z, F.Fn(Nt.Home.rt{}, n, b))), False{}, E.ne.h(z, F.Fn(Nt.Home.rt{}, n, b), e)) :
        {St.Where.if(_, i, St.Slots.where(Lk.Funcs.slots(F.Fns.of(rest, Nt.Home.rt{}, 1n+n, Nil{}), Lk.Slots.free(m, Nil{})), U32.inc(i), z)) == None{} : Re.Where()}
      rt.none(rest, 1n+n, m, U32.inc(i), z, e)

def def.not.rt(h: Nt.Home, d: Ol.Def(h)) -> {Cmp.is_eq(Hm.Home.cmp(h, Nt.Home.rt{})) == False{} : Bool}:
  match h:
    case Nt.Home.def{Nt.Side.call{}, _}:
      {==}
    case Nt.Home.def{Nt.Side.value{}, _}:
      {==}
    case Nt.Home.def{Nt.Side.tree{}, _}:
      {==}
    case Nt.Home.rt{}:
      K.ff({Cmp.is_eq(Hm.Home.cmp(Nt.Home.rt{}, Nt.Home.rt{})) == False{} : Bool}, d)

def runtime.none(+rt: Ob.Obj, +z: Lk.Func, +e: {Cmp.is_eq(Hm.Home.cmp(F.H(z), Nt.Home.rt{})) == False{} : Bool}) -> {St.Slots.where(Lk.Runtime.slots(rt), 0, z) == None{} : Re.Where()}:
  +m = Lk.Runtime.free(Lk.Obj.count(rt))
  %Equal.sym(F.Fns(), Lk.Home.funcs(Nt.Home.rt{}, rt, Nil{}), F.Fns.of(Lk.Obj.bodies(rt), Nt.Home.rt{}, 0n, Nil{}), F.home.funcs(Nt.Home.rt{}, rt, Nil{})) : {St.Slots.where(Lk.Funcs.slots(_, Lk.Slots.free(m, Nil{})), 0, z) == None{} : Re.Where()}
  rt.none(Lk.Obj.bodies(rt), 0n, m, 0, z, e)

# the parts but for the runtime's
def Tail(+deep: Nat, +l: Lk.Linked) -> List<&2, Lk.Part>:
  Lk.Pages.parts(deep, Lk.Linked.pages(l), 0, Lk.Linked.layout(l), [Lk.Linked.over(l)])

def tail.where(+deep: Nat, +l: Lk.Linked, +z: Lk.Func, +g: R.Good(deep, U32.to_nat(Lk.Linked.width(l)), 0n, Lk.Linked.layout(l), deep, Lk.Linked.pages(l))) -> {St.Parts.where(Tail(deep, l), z) == Nums(deep, l, z) : Re.Where()}:
  +y = Lk.Linked.layout(l)
  +t = Lk.Linked.pages(l)
  Equal.trans(Re.Where(), St.Parts.where(Tail(deep, l), z), E.First(U32, W.TAt(deep, t, 0, y, z), St.Parts.where([Lk.Linked.over(l)], z)), Nums(deep, l, z),
    parts.tree(deep, t, U32.to_nat(Lk.Linked.width(l)), 0n, 0, y, y, deep, [Lk.Linked.over(l)], z, g),
    (%Equal.sym(Re.Where(), E.First(U32, St.Slots.where(Pu.Over(t), Lk.Layout.at(y, Lk.Linked.width(l)), z), None{}), St.Slots.where(Pu.Over(t), Lk.Layout.at(y, Lk.Linked.width(l)), z), E.or.none(U32, St.Slots.where(Pu.Over(t), Lk.Layout.at(y, Lk.Linked.width(l)), z))) :
       {E.First(U32, W.TAt(deep, t, 0, y, z), _) == Nums(deep, l, z) : Re.Where()}; {==}))

def number.where(+deep: Nat, +l: Lk.Linked, +z: Lk.Func, +e: {Cmp.is_eq(Hm.Home.cmp(F.H(z), Nt.Home.rt{})) == False{} : Bool}, +g: R.Good(deep, U32.to_nat(Lk.Linked.width(l)), 0n, Lk.Linked.layout(l), deep, Lk.Linked.pages(l))) ->
  {Number(Nums(deep, l, z)) == Maybe.default(&2, U32, St.Parts.where(Con{Lk.Linked.first(l), Tail(deep, l)}, z), 0) : U32}:
  %Equal.sym(Re.Where(), St.Slots.where(Lk.Runtime.slots(Lk.Linked.runtime(l)), 0, z), None{}, runtime.none(Lk.Linked.runtime(l), z, e)) : {Number(Nums(deep, l, z)) == Maybe.default(&2, U32, E.First(U32, _, St.Parts.where(Tail(deep, l), z)), 0) : U32}
  %Equal.sym(Re.Where(), St.Parts.where(Tail(deep, l), z), Nums(deep, l, z), tail.where(deep, l, z, g)) : {Number(Nums(deep, l, z)) == Maybe.default(&2, U32, _, 0) : U32}
  {==}

def where.tail(+l: Lk.Linked, +z: Lk.Func) -> {Maybe.default(&2, U32, St.Parts.where(Con{Lk.Linked.first(l), Tail(Lk.Pages.depth(), l)}, z), 0) == St.Where(l, z) : U32}:
  {==}

# FACT: the number of a function is that of its slot among the parts
def nums.where(+l: Lk.Linked, +z: Lk.Func, +e: {Cmp.is_eq(Hm.Home.cmp(F.H(z), Nt.Home.rt{})) == False{} : Bool}, +g: R.Good(Lk.Pages.depth(), U32.to_nat(Lk.Linked.width(l)), 0n, Lk.Linked.layout(l), Lk.Pages.depth(), Lk.Linked.pages(l))) -> {Number(Nums(Lk.Pages.depth(), l, z)) == St.Where(l, z) : U32}:
  Equal.trans(U32, Number(Nums(Lk.Pages.depth(), l, z)), Maybe.default(&2, U32, St.Parts.where(Con{Lk.Linked.first(l), Tail(Lk.Pages.depth(), l)}, z), 0), St.Where(l, z), number.where(Lk.Pages.depth(), l, z, e, g), where.tail(l, z))

# A program from nothing
# ----------------------

def empty.obj(h: Nt.Home) -> {Me.Its(Lk.Linked.members(Lk.Linked.empty()), h) == G.Get(Ob.Obj, Nil{}, h) : Maybe<&2, Ob.Obj>}:
  match h:
    case Nt.Home.def{Nt.Side.call{}, _}:
      {==}
    case Nt.Home.def{Nt.Side.value{}, _}:
      {==}
    case Nt.Home.def{Nt.Side.tree{}, _}:
      {==}
    case Nt.Home.rt{}:
      {==}

def empty.zero(h: Nt.Home, -u: Nat) -> {Me.Num(Lk.Linked.members(Lk.Linked.empty()), h, u) == 0 : U32}:
  match h:
    case Nt.Home.def{Nt.Side.call{}, _}:
      {==}
    case Nt.Home.def{Nt.Side.value{}, _}:
      {==}
    case Nt.Home.def{Nt.Side.tree{}, _}:
      {==}
    case Nt.Home.rt{}:
      {==}

def empty.num(+deep: Nat, +h: Nt.Home, +u: Nat, +c: Ob.Body, +dp: Hs.Deep(deep)) -> {Me.Num(Lk.Linked.members(Lk.Linked.empty()), h, u) == Number(Nums(deep, Lk.Linked.empty(), F.Fn(h, u, c))) : U32}:
  +l = {Lk.Linked.empty() : Lk.Linked}
  Equal.trans(U32, Me.Num(Lk.Linked.members(l), h, u), 0, Number(Nums(deep, l, F.Fn(h, u, c))), empty.zero(h, u),
    Equal.cong(Re.Where(), U32, m => Number(m), None{}, Nums(deep, l, F.Fn(h, u, c)), Equal.sym(Re.Where(), Nums(deep, l, F.Fn(h, u, c)), None{},
      none.spot(deep, Nil{}, Lk.Linked.width(l), Lk.Linked.layout(l), Lk.Linked.layout(l), Lk.Linked.pages(l), h, u, c, dp, Sp.paged.right(deep, Nil{}, l, Sp.empty.paged(deep)), {==}))))

# the program of the homes ps, for any depth
def From(+rt: Ob.Obj, +ps: List<&2, Nb.Part>, +deep: Nat) -> Lk.Linked:
  Lk.Step.linked(Lk.Step.on(Lk.Linked.empty(), Lk.Linked.edited(Lk.Linked.empty(), rt, Nb.Parts.edits(ps)), Nb.Parts.edits(ps), deep))

def from.is(+rt: Ob.Obj, +ps: List<&2, Nb.Part>, +deep: Nat) -> {Lk.Step.linked(Lk.Step.on(Lk.Linked.empty(), Lk.Linked.edited(Lk.Linked.empty(), rt, Nb.Parts.edits(ps)), Nb.Parts.edits(ps), deep)) == From(rt, ps, deep) : Lk.Linked}:
  {==}

def linked.from(+rt: Ob.Obj, +ps: List<&2, Nb.Part>) -> {Nb.Parts.linked(rt, ps) == From(rt, ps, Lk.Pages.depth()) : Lk.Linked}:
  Equal.trans(Lk.Linked, Nb.Parts.linked(rt, ps), Lk.Step.linked(Lk.Step.on(Lk.Linked.empty(), Lk.Linked.edited(Lk.Linked.empty(), rt, Nb.Parts.edits(ps)), Nb.Parts.edits(ps), Lk.Pages.depth())), From(rt, ps, Lk.Pages.depth()), Mk.parts(rt, ps), from.is(rt, ps, Lk.Pages.depth()))

def Fresh(+rt: Ob.Obj, +ps: List<&2, Nb.Part>) -> Data:
  {N.fits(Nu.n27(), Lk.Linked.count(Lk.Linked.edited(Lk.Linked.empty(), rt, Nb.Parts.edits(ps)))) == True{} : Bool}

def fresh.of(+rt: Ob.Obj, +ps: List<&2, Nb.Part>, fits: {Lk.Linked.fits(Nb.Parts.linked(rt, ps)) == True{} : Bool}) -> Fresh(rt, ps):
  %Ne.step.count(Lk.Linked.empty(), Lk.Linked.edited(Lk.Linked.empty(), rt, Nb.Parts.edits(ps)), Nb.Parts.edits(ps), Lk.Pages.depth()) : {N.fits(Nu.n27(), _) == True{} : Bool}
  %Mk.parts(rt, ps) : {N.fits(Nu.n27(), Lk.Linked.count(_)) == True{} : Bool}
  Fi.fits.count(Nb.Parts.linked(rt, ps), fits)

def from.obj(+rt: Ob.Obj, +ps: List<&2, Nb.Part>, +deep: Nat, +h: Nt.Home, +dp: Hs.Deep(deep), +new: Ne.New(ps, Ne.Rt(rt)), +few: Fresh(rt, ps), +d: Ol.Def(h)) -> {Me.Its(Lk.Linked.members(From(rt, ps, deep)), h) == Nb.Parts.find(ps, h) : Maybe<&2, Ob.Obj>}:
  Equal.trans(Maybe<&2, Ob.Obj>, Me.Its(Lk.Linked.members(From(rt, ps, deep)), h), G.Get(Ob.Obj, G.Reg.edits(Ob.Obj, Nb.Parts.edits(ps), Nil{}), h), Nb.Parts.find(ps, h),
    step.obj(Lk.Linked.empty(), deep, rt, Nb.Parts.edits(ps), Nil{}, h, dp, d, Unit{}, Ne.fair(ps, Ne.Rt(rt), {==}, new), Mk.empty.starts(rt, Nb.Parts.edits(ps)), Sp.empty.paged(deep), {==}, few, empty.obj(h)),
    (%Equal.sym(G.Reg(Ob.Obj), G.Reg.edits(Ob.Obj, Nb.Parts.edits(ps), Nil{}), St.Homes.of(ps), Ne.homes.is(ps)) : {G.Get(Ob.Obj, _, h) == Nb.Parts.find(ps, h) : Maybe<&2, Ob.Obj>}; Ne.get(ps, rt, h, new)))

def from.num(+rt: Ob.Obj, +ps: List<&2, Nb.Part>, +deep: Nat, +h: Nt.Home, +u: Nat, +c: Ob.Body, +dp: Hs.Deep(deep), +new: Ne.New(ps, Ne.Rt(rt)), +few: Fresh(rt, ps), +d: Ol.Def(h), +hu: Ol.Fits(u)) ->
  {Me.Num(Lk.Linked.members(From(rt, ps, deep)), h, u) == Number(Nums(deep, From(rt, ps, deep), F.Fn(h, u, c))) : U32}:
  step.num(Lk.Linked.empty(), deep, rt, Nb.Parts.edits(ps), Nil{}, h, u, c, dp, d, hu, Unit{}, Ne.fair(ps, Ne.Rt(rt), {==}, new), Mk.empty.starts(rt, Nb.Parts.edits(ps)), Sp.empty.paged(deep), {==}, few, empty.obj(h), empty.num(deep, h, u, c, dp))

def its.is(+ms: Me.Members(), +h: Nt.Home) -> {Me.Its(ms, h) == Lk.Member.obj(Hm.Homes.get(Lk.Member, h, ms)) : Maybe<&2, Ob.Obj>}:
  {==}

def member.got(+rt: Ob.Obj, +ps: List<&2, Nb.Part>, +h: Nt.Home, +new: Ne.New(ps, Ne.Rt(rt)), +fits: {Lk.Linked.fits(Nb.Parts.linked(rt, ps)) == True{} : Bool}, +d: Ol.Def(h)) -> {Lk.Member.obj(Hm.Homes.get(Lk.Member, h, Lk.Linked.members(Nb.Parts.linked(rt, ps)))) == Nb.Parts.find(ps, h) : Maybe<&2, Ob.Obj>}:
  %its.is(Lk.Linked.members(Nb.Parts.linked(rt, ps)), h) : {_ == Nb.Parts.find(ps, h) : Maybe<&2, Ob.Obj>}
  %Equal.sym(Lk.Linked, Nb.Parts.linked(rt, ps), From(rt, ps, Lk.Pages.depth()), linked.from(rt, ps)) : {Me.Its(Lk.Linked.members(_), h) == Nb.Parts.find(ps, h) : Maybe<&2, Ob.Obj>}
  from.obj(rt, ps, Lk.Pages.depth(), h, Hs.deep(), new, fresh.of(rt, ps, fits), d)

def as.maybe(-a: Maybe<&2, Ob.Obj>, -b: Maybe<&2, Ob.Obj>, h: {a == b : Maybe<&2, Ob.Obj>}) -> {a == b : Maybe<&2, Ob.Obj>}:
  h

# FACT: each home has its object in the program of the homes ps
def member.obj(+rt: Ob.Obj, +ps: List<&2, Nb.Part>, +h: Nt.Home, +new: {Nb.Parts.are_new(ps, [Pt.Part{Nt.Home.rt{}, rt}]) == True{} : Bool}, +fits: {Lk.Linked.fits(Nb.Parts.linked(rt, ps)) == True{} : Bool}, +d: {Tu.Home.is_def(h) == True{} : Bool}) ->
  {Lk.Member.obj(Hm.Homes.get(Lk.Member, h, Lk.Linked.members(Nb.Parts.linked(rt, ps)))) == Nb.Parts.find(ps, h) : Maybe<&2, Ob.Obj>}:
  as.maybe(Lk.Member.obj(Hm.Homes.get(Lk.Member, h, Lk.Linked.members(Nb.Parts.linked(rt, ps)))), Nb.Parts.find(ps, h), member.got(rt, ps, h, new, fits, d))

def num.of(h: Nt.Home, -l: Lk.Linked, -u: Nat, d: Ol.Def(h)) -> {Me.Num(Lk.Linked.members(l), h, u) == Nb.Num.fn(l, h, u) : U32}:
  match h:
    case Nt.Home.def{_, _}:
      {==}
    case Nt.Home.rt{}:
      K.ff({Me.Num(Lk.Linked.members(l), Nt.Home.rt{}, u) == Nb.Num.fn(l, Nt.Home.rt{}, u) : U32}, d)

# FACT: each function has the number of its slot in the program of the homes ps
def parts.number(+rt: Ob.Obj, +ps: List<&2, Nb.Part>, +h: Nt.Home, +u: Nat, +b: Ob.Body, +new: Ne.New(ps, Ne.Rt(rt)), +fits: {Lk.Linked.fits(Nb.Parts.linked(rt, ps)) == True{} : Bool}, +d: {Tu.Home.is_def(h) == True{} : Bool}, +hu: {N.fits(Nu.n32(), u) == True{} : Bool}) ->
  {Nb.Num.fn(Nb.Parts.linked(rt, ps), h, u) == St.Where(Nb.Parts.linked(rt, ps), F.Fn(h, u, b)) : U32}:
  +l = Nb.Parts.linked(rt, ps)
  +z = F.Fn(h, u, b)
  %num.of(h, l, u, d) : {_ == St.Where(l, z) : U32}
  Equal.trans(U32, Me.Num(Lk.Linked.members(l), h, u), Number(Nums(Lk.Pages.depth(), l, z)), St.Where(l, z),
    (%Equal.sym(Lk.Linked, Nb.Parts.linked(rt, ps), From(rt, ps, Lk.Pages.depth()), linked.from(rt, ps)) : {Me.Num(Lk.Linked.members(_), h, u) == Number(Nums(Lk.Pages.depth(), _, F.Fn(h, u, b))) : U32};
     from.num(rt, ps, Lk.Pages.depth(), h, u, b, Hs.deep(), new, fresh.of(rt, ps, fits), d, hu)),
    nums.where(l, z, def.not.rt(h, d), Pa.right.good(Lk.Pages.depth(), St.Homes.of(ps), Lk.Linked.width(l), Lk.Linked.layout(l), Lk.Linked.pages(l), Sp.paged.right(Lk.Pages.depth(), St.Homes.of(ps), l, Ne.paged(rt, ps, new, fits)))))
