# Link: the numbers of a program
# ==============================
#
# After a step each function has the number of the slot where it is (step.num), and each
# home its object (step.obj).

import Base
import ../../Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/num.bend as N
import ../../shared/wasm/numop.bend as Q
import ../impl.bend as Lk
import ../numbers.bend as Nb
import ./num_order.bend as O
import ./num_func.bend as F
import ./num_reg.bend as G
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
def tot(+deep: Nat, +g: G.Reg(), +b: U32, +y: Lk.Layout, +w: Lk.Pages, +h: Nt.Home, +u: Nat, +c0: Ob.Body, +dp: Hs.Deep(deep), +r: Pa.Right(deep, g, b, y, w)) -> {Tot2(deep, w, F.Fn(h, u, c0)) == C.One(St.Fun(g, h, u)) : Nat}:
  %Equal.sym(Nat, C.Slots.times(Pu.Over(w), F.Fn(h, u, c0)), C.Fns.times(Ti.Plain(w), F.Fn(h, u, c0)), Pu.over.times(deep, w, U32.to_nat(b), y, F.Fn(h, u, c0), Pa.right.good(deep, g, b, y, w, r))) :
    {Nat.add(W.TTimes(deep, w, F.Fn(h, u, c0)), _) == C.One(St.Fun(g, h, u)) : Nat}
  To.total(deep, g, b, y, w, h, u, c0, dp, r)

def one.le(m: E.One()) -> {Nat.is_le(C.One(m), 1n) == True{} : Bool}:
  match m:
    case Some{_}:
      {==}
    case None{}:
      {==}

def tot.le(+deep: Nat, +g: G.Reg(), +b: U32, +y: Lk.Layout, +w: Lk.Pages, +h: Nt.Home, +u: Nat, +c0: Ob.Body, +dp: Hs.Deep(deep), +r: Pa.Right(deep, g, b, y, w)) -> {Nat.is_le(Tot2(deep, w, F.Fn(h, u, c0)), 1n) == True{} : Bool}:
  %Equal.sym(Nat, Tot2(deep, w, F.Fn(h, u, c0)), C.One(St.Fun(g, h, u)), tot(deep, g, b, y, w, h, u, c0, dp, r)) : {Nat.is_le(_, 1n) == True{} : Bool}
  one.le(St.Fun(g, h, u))

def one.none(m: E.One(), h: {C.One(m) == 0n : Nat}) -> {m == None{} : E.One()}:
  match m:
    case Some{+f}:
      K.zero.succ({Some{f} == None{} : E.One()}, 0n, Equal.sym(Nat, 1n, 0n, h))
    case None{}:
      {==}

# FACT: a function without a number is not in the program
def spot.none(+deep: Nat, +g: G.Reg(), +b: U32, +y: Lk.Layout, +v: Lk.Layout, +w: Lk.Pages, +h: Nt.Home, +u: Nat, +c0: Ob.Body, +dp: Hs.Deep(deep), +r: Pa.Right(deep, g, b, y, w), +e: {Spot(deep, w, v, b, F.Fn(h, u, c0)) == None{} : Re.Where()}) -> {St.Fun(g, h, u) == None{} : E.One()}:
  +n = Pu.first.none(W.TAt(deep, w, 0, v, F.Fn(h, u, c0)), Re.At(Pu.Over(w), Lk.Layout.at(v, b), F.Fn(h, u, c0)), e)
  one.none(St.Fun(g, h, u), (%tot(deep, g, b, y, w, h, u, c0, dp, r) : {_ == 0n : Nat};
    %Equal.sym(Nat, W.TTimes(deep, w, F.Fn(h, u, c0)), 0n, Pu.tat.zero(deep, w, 0, v, F.Fn(h, u, c0), K.p2.fst({W.TAt(deep, w, 0, v, F.Fn(h, u, c0)) == None{} : Re.Where()}, {Re.At(Pu.Over(w), Lk.Layout.at(v, b), F.Fn(h, u, c0)) == None{} : Re.Where()}, n))) :
      {Nat.add(_, C.Slots.times(Pu.Over(w), F.Fn(h, u, c0))) == 0n : Nat};
    Pu.at.zero(Pu.Over(w), Lk.Layout.at(v, b), F.Fn(h, u, c0), K.p2.snd({W.TAt(deep, w, 0, v, F.Fn(h, u, c0)) == None{} : Re.Where()}, {Re.At(Pu.Over(w), Lk.Layout.at(v, b), F.Fn(h, u, c0)) == None{} : Re.Where()}, n))))

# FACT: and the other way round, for any layout v
def none.spot(+deep: Nat, +g: G.Reg(), +b: U32, +y: Lk.Layout, +v: Lk.Layout, +w: Lk.Pages, +h: Nt.Home, +u: Nat, +c0: Ob.Body, +dp: Hs.Deep(deep), +r: Pa.Right(deep, g, b, y, w), +e: {St.Fun(g, h, u) == None{} : E.One()}) -> {Spot(deep, w, v, b, F.Fn(h, u, c0)) == None{} : Re.Where()}:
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

def fun.zero(+g: G.Reg(), +h: Nt.Home, +u: Nat, e: {St.Count(g) == 0n : Nat}) -> {St.Fun(g, h, u) == None{} : E.One()}:
  E.of.past(G.Get(g, h), h, u, K.le.trans(Lk.Maybe.count(G.Get(g, h)), 0n, u, (%e : {Nat.is_le(Lk.Maybe.count(G.Get(g, h)), _) == True{} : Bool}; Ol.count.le(g, h)), K.le.of_zero(u)))

# the pages of before have the same numbers in the layout of after
def turn(b: Bool, +deep: Nat, +g: G.Reg(), +n: Nat, +y: Lk.Layout, +v: Lk.Layout, +w: Lk.Pages, +h: Nt.Home, +u: Nat, +c0: Ob.Body, +dp: Hs.Deep(deep), +r: Pa.Right(deep, g, Sp.Wide(n), y, w), en: {n == St.Count(g) : Nat}, eb: {Nat.is_eq(n, 0n) == b : Bool}, st: {Bool.or(b, Lk.Layout.is_eq(y, v)) == True{} : Bool}) ->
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

def of.home(p: G.Obj(), +h: Nt.Home, +u: Nat, l: Re.Where(), +n: U32, i: Ol.Is(E.Of(p, h, u))) -> {Me.Got(p, l, n) == Maybe.default(&2, U32, l, n) : U32}:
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
def close.some(l: Re.Where(), +m: U32, +o: Re.Where(), +p: G.Obj(), +h: Nt.Home, +u: Nat, +n: U32, r: Re.Rel(l, Some{m}, o), +i: Ol.Is(E.Of(p, h, u)), e: {n == Number(o) : U32}) -> {Me.Got(p, l, n) == m : U32}:
  match l:
    case Some{+k}:
      Equal.trans(U32, Me.Got(p, Some{k}, n), k, m, of.home(p, h, u, Some{k}, n, i), Equal.sym(U32, m, k, K.some.inj(U32, m, k, r)))
    case None{}:
      Equal.trans(U32, Me.Got(p, None{}, n), n, m, of.home(p, h, u, None{}, n, i), Equal.trans(U32, n, Number(o), m, e, Equal.cong(Re.Where(), U32, x => Number(x), o, Some{m}, r)))

def close.none(l: Re.Where(), +o: Re.Where(), +p: G.Obj(), +n: U32, r: Re.Rel(l, None{}, o), e: {n == 0 : U32}) -> {Me.Got(p, l, n) == 0 : U32}:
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
def step.num.if(w2: Re.Where(), +l: Re.Where(), +w1: Re.Where(), +es: List<&2, Lk.Edit>, +g: G.Reg(), +ms: Me.Members(), +h: Nt.Home, +u: Nat, +c0: Ob.Body, +d: Ol.Def(h), +hu: Ol.Fits(u), +gi: G.Is(g), +s: Ol.Small(g), +f: E.Fair(es, g),
  r: Re.Rel(l, w2, w1), old: {Me.Num(ms, h, u) == Number(w1) : U32},
  no: {w2 == None{} : Re.Where()} -> {St.Fun(G.Reg.edits(es, g), h, u) == None{} : E.One()}, yes: {St.Fun(G.Reg.edits(es, g), h, u) == None{} : E.One()} -> {w2 == None{} : Re.Where()}, was: {St.Fun(g, h, u) == None{} : E.One()} -> {w1 == None{} : Re.Where()}) ->
  {Me.Got(G.Get(G.Reg.edits(es, g), h), l, Me.Num(Ol.Now(es, ms), h, u)) == Number(w2) : U32}:
  match w2:
    case None{}:
      close.none(l, w1, G.Get(G.Reg.edits(es, g), h), Me.Num(Ol.Now(es, ms), h, u), r,
        Ol.old.goes(es, g, ms, h, u, c0, d, hu, gi, s, f, no({==}), e => Equal.trans(U32, Me.Num(ms, h, u), Number(w1), 0, old, Equal.cong(Re.Where(), U32, x => Number(x), w1, None{}, was(e)))))
    case Some{+m}:
      +i = some.is(St.Fun(G.Reg.edits(es, g), h, u), e => K.none.some(U32, {True{} == False{} : Bool}, m, Equal.sym(Re.Where(), Some{m}, None{}, yes(e))))
      close.some(l, m, w1, G.Get(G.Reg.edits(es, g), h), h, u, Me.Num(Ol.Now(es, ms), h, u), r, i,
        Equal.trans(U32, Me.Num(Ol.Now(es, ms), h, u), Me.Num(ms, h, u), Number(w1), Ol.old.stays(es, g, ms, h, u, c0, d, hu, gi, s, f, i), old))

def small.of(+g: G.Reg(), +n: Nat, e: {n == St.Count(g) : Nat}, h: {N.fits(27n, n) == True{} : Bool}) -> Ol.Small(g):
  %e : {N.fits(27n, _) == True{} : Bool}
  h

# FACT: each function has the number of its slot after a step, when it had it before
def step.num(o: Lk.Linked, +deep: Nat, +rt: Ob.Obj, +es: List<&2, Lk.Edit>, +g: G.Reg(), +h: Nt.Home, +u: Nat, +c0: Ob.Body, +dp: Hs.Deep(deep), +d: Ol.Def(h), +hu: Ol.Fits(u), +gi: G.Is(g), +fr: E.Fair(es, g), +st: {Mk.Starts(o, rt, es) == True{} : Bool}, +p: St.Paged(deep, g, o),
  +so: {N.fits(27n, Lk.Linked.count(o)) == True{} : Bool}, +few: {N.fits(27n, Lk.Linked.count(Lk.Linked.edited(o, rt, es))) == True{} : Bool},
  +oo: {Me.Its(Lk.Linked.members(o), h) == G.Get(g, h) : G.Obj()}, +on: {Me.Num(Lk.Linked.members(o), h, u) == Number(Nums(deep, o, F.Fn(h, u, c0))) : U32}) ->
  {Me.Num(Lk.Linked.members(Lk.Step.linked(Lk.Step.on(o, Lk.Linked.edited(o, rt, es), es, deep))), h, u) == Number(Nums(deep, Lk.Step.linked(Lk.Step.on(o, Lk.Linked.edited(o, rt, es), es, deep)), F.Fn(h, u, c0))) : U32}:
  match o:
    case Lk.Linked{+old, +ms, +ls, +n, +t}:
      +l = {Lk.Linked{old, ms, ls, n, t} : Lk.Linked}
      +m = Lk.Edits.count(es, n)
      +g2 = G.Reg.edits(es, g)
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
        (%Equal.sym(G.Obj(), Me.Its(Ol.Now(es, ms), h), G.Get(g2, h), Ol.old.obj(es, g, ms, h, d, gi, s1, fr, oo)) : {Me.Got(_, Me.Last(ps, z), Me.Num(Ol.Now(es, ms), h, u)) == Number(Spot(deep, x, v, c, z)) : U32};
         step.num.if(Spot(deep, x, v, c, z), Me.Last(ps, z), Spot(deep, t, y, b, z), es, g, ms, h, u, c0, d, hu, gi, s1, fr, rl, on,
           e => spot.none(deep, g2, c, v, v, x, h, u, c0, dp, r2, e), e => none.spot(deep, g2, c, v, v, x, h, u, c0, dp, r2, e), e => none.spot(deep, g, b, y, y, t, h, u, c0, dp, r1, e))))
