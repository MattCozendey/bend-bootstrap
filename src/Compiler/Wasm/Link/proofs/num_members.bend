# Link: the numbers of a program
# ==============================
#
# After a step each function has the number of the slot where it is (step.num), and each
# home its object (step.obj). For a program from nothing: parts.number and member.obj.

import Base
import ../../../Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../impl.bend as Lk
import ../numbers.bend as Nb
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
import ./num_first.bend as Fi
import ./num_new.bend as Ne
import ../../../../Shared/proofs/split.bend as By
import ../../../../Shared/proofs/arith.bend as A1
import ../../../../Shared/shared.bend as Sha
import ./num_moves.bend as Num
import ./terms.bend as Te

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
  -t2 = St.Fun(g, h, u)
  +t1 = F.Fn(h, u, c0)
  -t3 = Nat.is_lt(Num.Pg(deep, b, t1), R.Two(deep))
  %Equal.sym(Nat, C.Slots.times(Pu.Over(w), t1), C.Fns.times(Ti.Plain(w), t1), (%Pu.over.is(deep, w, U32.to_nat(b), y, Pa.right.good(deep, g, b, y, w, r)) : {C.Slots.times(Pu.Over(w), t1) == C.Fns.times(_, t1) : Nat}; Pu.funcs.times(Lk.Pages.over(w, Nil{}), t1))) :
    {Nat.add(W.TTimes(deep, w, t1), _) == C.One(t2) : Nat}
  Equal.trans(Nat, To.Tot(deep, w, t1), Sha.Nat.only_if(To.Among(deep, 0n, Num.Pg(deep, b, t1)), C.One(t2)), C.One(t2), To.tree.tot(deep, Nil{}, U32.to_nat(b), 0n, deep, g, b, y, w, h, u, c0, {==}, dp, r, Pa.right.good(deep, g, b, y, w, r)), (%Equal.sym(Bool, Nat.is_le(0n, Num.Pg(deep, b, t1)), True{}, K.le.of_zero(Num.Pg(deep, b, t1))) : {Sha.Nat.only_if(Bool.and(_, t3), C.One(t2)) == C.One(t2) : Nat}; %Equal.sym(Bool, t3, True{}, Hs.page.small(deep, F.X(h, u), b, dp)) : {Sha.Nat.only_if(Bool.and(True{}, _), C.One(t2)) == C.One(t2) : Nat}; {==}))

def tot.le(+deep: Nat, +g: G.Reg(), +b: U32, +y: Lk.Layout, +w: Lk.Pages, +h: Nt.Home, +u: Nat, +c0: Ob.Body, +dp: Hs.Deep(deep), +r: Pa.Right(deep, g, b, y, w)) -> K.Yes(Nat.is_le(Tot2(deep, w, F.Fn(h, u, c0)), 1n)):
  %Equal.sym(Nat, Tot2(deep, w, F.Fn(h, u, c0)), C.One(St.Fun(g, h, u)), tot(deep, g, b, y, w, h, u, c0, dp, r)) : K.Yes(Nat.is_le(_, 1n))
  {\{Some: _ => {==}; \{None: {==}; \{}}} : @m2: E.One() -> K.Yes(Nat.is_le(C.One(m2), 1n))}(St.Fun(g, h, u))

# FACT: a function without a number is not in the program
def spot.none(+deep: Nat, +g: G.Reg(), +b: U32, +y: Lk.Layout, +v: Lk.Layout, +w: Lk.Pages, +h: Nt.Home, +u: Nat, +c0: Ob.Body, +dp: Hs.Deep(deep), +r: Pa.Right(deep, g, b, y, w), +e: {Spot(deep, w, v, b, F.Fn(h, u, c0)) == None{} : Re.Where()}) -> {St.Fun(g, h, u) == None{} : E.One()}:
  +t1 = F.Fn(h, u, c0)
  +t3 = W.TAt(deep, w, 0, v, t1)
  -t2 = Re.At(Pu.Over(w), Lk.Layout.at(v, b), t1)
  +n = Pu.first.none(t3, t2, e)
  {\{Some: f => h2 => K.zero.succ({Some{f} == None{} : E.One()}, 0n, Equal.sym(Nat, 1n, 0n, h2)); \{None: h2 => {==}; \{}}} : @m2: E.One() -> @h2: {C.One(m2) == 0n : Nat} -> {m2 == None{} : E.One()}}(St.Fun(g, h, u), (%tot(deep, g, b, y, w, h, u, c0, dp, r) : {_ == 0n : Nat}; %Equal.sym(Nat, W.TTimes(deep, w, t1), 0n, Pu.tat.zero(deep, w, 0, v, t1, K.p2.fst({t3 == None{} : Re.Where()}, {t2 == None{} : Re.Where()}, n))) : {Nat.add(_, C.Slots.times(Pu.Over(w), t1)) == 0n : Nat}; Pu.at.zero(Pu.Over(w), Lk.Layout.at(v, b), t1, K.p2.snd({t3 == None{} : Re.Where()}, {t2 == None{} : Re.Where()}, n))))

# FACT: and the other way round, for any layout v
def none.spot(+deep: Nat, +g: G.Reg(), +b: U32, +y: Lk.Layout, +v: Lk.Layout, +w: Lk.Pages, +h: Nt.Home, +u: Nat, +c0: Ob.Body, +dp: Hs.Deep(deep), +r: Pa.Right(deep, g, b, y, w), +e: {St.Fun(g, h, u) == None{} : E.One()}) -> {Spot(deep, w, v, b, F.Fn(h, u, c0)) == None{} : Re.Where()}:
  +t1 = F.Fn(h, u, c0)
  +z = t1
  +t = {(%e : {Tot2(deep, w, t1) == C.One(_) : Nat}; tot(deep, g, b, y, w, h, u, c0, dp, r)) : {Tot2(deep, w, t1) == 0n : Nat}}
  %Equal.sym(Re.Where(), W.TAt(deep, w, 0, v, t1), None{}, W.tat.none(deep, w, 0, v, t1, A1.add.none.l(W.TTimes(deep, w, t1), C.Slots.times(Pu.Over(w), t1), t))) :
    {E.First(U32, _, Re.At(Pu.Over(w), Lk.Layout.at(v, b), t1)) == None{} : Re.Where()}
  Re.at.none(Pu.Over(w), Lk.Layout.at(v, b), t1, A1.add.none.r(W.TTimes(deep, w, t1), C.Slots.times(Pu.Over(w), t1), t))

def Start(p: Lk.Part) -> U32:
  match p:
    case Lk.Part{_, i, _}:
      i

def over.rel(p: Lk.Part, q: Lk.Part, +z: Lk.Func, ho: Re.Few(Lk.Part.slots(p), z), +hn: Re.Few(Lk.Part.slots(q), z)) -> Re.Rel(Me.Last(Lk.Part.puts(p, q, Nil{}), z), Re.At(Lk.Part.slots(q), Start(q), z), Re.At(Lk.Part.slots(p), Start(p), z)):
  match p q:
    case Lk.Part{+j, +i, +ss} Lk.Part{+k, +x, +ts}:
      By.bool.of(Bool.and(Bool.not(U32.is_zero(i)), Te.and.of2(j, k, i, x)), b => Re.Rel(Me.Last(Re.Puts(Lk.Slots.or(Lk.Part.old.if(b, ss)), ts, x), z), Re.At(ts, x, z), Re.At(ss, i, z)), e => (%Equal.sym(U32, i, x, Q.eq.of(i, x, K.and.r(U32.is_eq(j, k), U32.is_eq(i, x), K.and.r(Bool.not(U32.is_zero(i)), Te.and.of2(j, k, i, x), e)))) : Re.Rel(Me.Last(Re.Puts(ss, ts, x), z), Re.At(ts, x, z), Re.At(ss, _, z)); Re.pair(ss, ts, x, z, ho, hn)), e => Re.rel.any(Me.Last(Re.Puts(Nil{}, ts, x), z), Re.At(ts, x, z), Re.At(ss, i, z), Re.pair(Nil{}, ts, x, z, {==}, hn)))

# the pages of before have the same numbers in the layout of after
def turn(b: Bool, +deep: Nat, +g: G.Reg(), +n: Nat, +y: Lk.Layout, +v: Lk.Layout, +w: Lk.Pages, +h: Nt.Home, +u: Nat, +c0: Ob.Body, +dp: Hs.Deep(deep), +r: Pa.Right(deep, g, Sp.Wide(n), y, w), en: {n == St.Count(g) : Nat}, eb: {Nat.is_eq(n, 0n) == b : Bool}, st: K.Yes(Bool.or(b, Lk.Layout.is_eq(y, v)))) ->
  {W.TAt(deep, w, 0, y, F.Fn(h, u, c0)) == W.TAt(deep, w, 0, v, F.Fn(h, u, c0)) : Re.Where()}:
  match b:
    case True{}:
      +t1 = F.Fn(h, u, c0)
      +z = t1
      +e = E.of.past(G.Get(g, h), h, u, K.le.trans(Lk.Maybe.count(G.Get(g, h)), 0n, u, (%Equal.trans(Nat, St.Count(g), n, 0n, Equal.sym(Nat, n, St.Count(g), en), K.eq.nat(n, 0n, eb)) : K.Yes(Nat.is_le(Lk.Maybe.count(G.Get(g, h)), _)); Ol.count.le(g, h)), K.le.of_zero(u)))
      +t = {(%e : {Tot2(deep, w, t1) == C.One(_) : Nat}; tot(deep, g, Sp.Wide(n), y, w, h, u, c0, dp, r)) : {Tot2(deep, w, t1) == 0n : Nat}}
      +q = A1.add.none.l(W.TTimes(deep, w, t1), C.Slots.times(Pu.Over(w), t1), t)
      %Equal.sym(Re.Where(), W.TAt(deep, w, 0, v, t1), None{}, W.tat.none(deep, w, 0, v, t1, q)) : {W.TAt(deep, w, 0, y, t1) == _ : Re.Where()}
      W.tat.none(deep, w, 0, y, t1, q)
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
  +ho: K.Yes(Nat.is_le(Tot2(deep, w, z), 1n)), +hn: K.Yes(Nat.is_le(Tot2(deep, Lk.Pages.change(deep, w, cs, U32.to_nat(c), 0, v, deep), z), 1n))) ->
  Re.Rel(Me.Last(Given(deep, w, cs, y, v, b, c, j, k), z), Spot(deep, Lk.Pages.change(deep, w, cs, U32.to_nat(c), 0, v, deep), v, c, z), Spot(deep, w, y, b, z)):
  +t5 = W.TAt(deep, w, 0, y, z)
  +t3 = Lk.Layout.at(v, c)
  +t2 = Lk.Layout.at(y, b)
  +x = Lk.Pages.change(deep, w, cs, U32.to_nat(c), 0, v, deep)
  +t4 = W.TAt(deep, x, 0, v, z)
  +t1 = Me.Last(Lk.Pages.puts(deep, w, x, cs, 0, v, Nil{}), z)
  +p = {Lk.Part{j, t2, Pu.Over(w)} : Lk.Part}
  +q = {Lk.Part{k, t3, Pu.Over(x)} : Lk.Part}
  +r = Lk.Part.puts(p, q, Nil{})
  %Equal.sym(Re.Where(), Me.Last(Given(deep, w, cs, y, v, b, c, j, k), z), E.First(U32, Me.Last(r, z), t1), W.tree.app(deep, w, x, cs, 0, v, r, z)) : Re.Rel(_, Spot(deep, x, v, c, z), Spot(deep, w, y, b, z))
  Re.both(t1, Me.Last(r, z), t4, Re.At(Pu.Over(x), t3, z), t5, Re.At(Pu.Over(w), t2, z),
    (%Equal.sym(Re.Where(), t5, W.TAt(deep, w, 0, v, z), et) : Re.Rel(t1, t4, _);
     W.tree.rel(deep, w, cs, U32.to_nat(c), 0, v, deep, z, A1.le.left(W.TTimes(deep, w, z), C.Slots.times(Pu.Over(w), z), 1n, ho), A1.le.left(W.TTimes(deep, x, z), C.Slots.times(Pu.Over(x), z), 1n, hn))),
    over.rel(p, q, z, A1.le.back(W.TTimes(deep, w, z), C.Slots.times(Pu.Over(w), z), 1n, ho), A1.le.back(W.TTimes(deep, x, z), C.Slots.times(Pu.Over(x), z), 1n, hn)),
    W.once.of(W.TTimes(deep, x, z), C.Slots.times(Pu.Over(x), z), t4, Re.At(Pu.Over(x), t3, z), g => W.tat.none(deep, x, 0, v, z, g), g => Re.at.none(Pu.Over(x), t3, z, g), hn),
    W.once.of(W.TTimes(deep, w, z), C.Slots.times(Pu.Over(w), z), t5, Re.At(Pu.Over(w), t2, z), g => W.tat.none(deep, w, 0, y, z, g), g => Re.at.none(Pu.Over(w), t2, z, g), ho))

# The numbers after a step
# ------------------------

def of.home(p: G.Obj(), +h: Nt.Home, +u: Nat, l: Re.Where(), +n: U32, i: Ol.Is(E.Of(p, h, u))) -> {Me.Got(p, l, n) == Maybe.default(&2, U32, l, n) : U32}:
  match p:
    case Some{_}:
      {==}
    case None{}:
      K.ff({n == Maybe.default(&2, U32, l, n) : U32}, i)

# p: the object of the home; l: the new number; n: the one of before
def close.some(l: Re.Where(), +m: U32, +o: Re.Where(), +p: G.Obj(), +h: Nt.Home, +u: Nat, +n: U32, r: Re.Rel(l, Some{m}, o), +i: Ol.Is(E.Of(p, h, u)), e: {n == Number(o) : U32}) -> {Me.Got(p, l, n) == m : U32}:
  match l:
    case Some{+k}:
      %Equal.sym(U32, m, k, K.some.inj(U32, m, k, r)) : {Me.Got(p, l, n) == _ : U32}
      of.home(p, h, u, l, n, i)
    case None{}:
      %r : {Me.Got(p, l, n) == Number(_) : U32}
      %e : {Me.Got(p, l, n) == _ : U32}
      of.home(p, h, u, l, n, i)

def part.fine(p: Lk.Part, +k: U32, +x: U32, +ts: Re.Slots(), h: Pu.Fine(ts)) -> Me.Fines(Lk.Part.puts(p, Lk.Part{k, x, ts}, Nil{})):
  match p:
    case Lk.Part{+j, +i, +ss}:
      Pu.slots.fine(Lk.Slots.or(Lk.Part.old(p, Lk.Part{k, x, ts})), ts, x, Nil{}, h, Unit{})

def small.of(+g: G.Reg(), +n: Nat, e: {n == St.Count(g) : Nat}, h: K.Yes(N.fits(27n, n))) -> Ol.Small(g):
  %e : K.Yes(N.fits(27n, _))
  h

# FACT: each function has the number of its slot after a step, when it had it before
def step.num(o: Lk.Linked, +deep: Nat, +rt: Ob.Obj, +es: List<&2, Lk.Edit>, +g: G.Reg(), +h: Nt.Home, +u: Nat, +c0: Ob.Body, +dp: Hs.Deep(deep), +d: Ol.Def(h), +hu: Ol.Fits(u), +gi: G.Is(g), +fr: E.Fair(es, g), +st: K.Yes(Mk.Starts(o, rt, es)), +p: St.Paged(deep, g, o),
  +so: K.Yes(N.fits(27n, Lk.Linked.count(o))), +few: K.Yes(N.fits(27n, Lk.Linked.count(Lk.Linked.edited(o, rt, es)))),
  +oo: {Me.Its(Lk.Linked.members(o), h) == G.Get(g, h) : G.Obj()}, +on: {Me.Num(Lk.Linked.members(o), h, u) == Number(Nums(deep, o, F.Fn(h, u, c0))) : U32}) ->
  {Me.Num(Lk.Linked.members(Lk.Step.linked(Lk.Step.on(o, Lk.Linked.edited(o, rt, es), es, deep))), h, u) == Number(Nums(deep, Lk.Step.linked(Lk.Step.on(o, Lk.Linked.edited(o, rt, es), es, deep)), F.Fn(h, u, c0))) : U32}:
  match o:
    case Lk.Linked{+old, +ms, +ls, +n, +t}:
      +t3 = Ol.Now(es, ms)
      +t2 = G.Reg.edits(es, g)
      +t1 = Me.Num(t3, h, u)
      +l = {o : Lk.Linked}
      +m = Lk.Edits.count(es, n)
      +g2 = t2
      +en = Sp.paged.count(deep, g, l, p)
      +em = Co.edits.count(es, g, n, gi, fr, en)
      +s1 = small.of(g, n, en, so)
      +t4 = {(+t2 = Lk.Edits.cuts(es); +t1 = Lk.Edits.members(es, ms); %Ol.edited(es, g, ms, h, d, fr) : {Ol.Num(Ol.Now(es, ms), h, u) == Me.Got(Lk.Member.obj(_), Ol.At0(E.in.cuts(es, h, u, c0)), Ob.Fns.at(Lk.Member.fns(_), u)) : U32}; %Ol.zeros.last(t2, F.Fn(h, u, c0)) : {Ol.Num(Ol.Now(es, ms), h, u) == Me.Got(Me.Its(t1, h), _, Ol.Num(t1, h, u)) : U32}; %Equal.sym(Me.Members(), Ol.Now(es, ms), Lk.Members.numbers(Ol.Zeros(t2), t1), Ol.zeros(t2, t1)) : {Ol.Num(_, h, u) == Me.Got(Me.Its(t1, h), Me.Last(Ol.Zeros(t2), F.Fn(h, u, c0)), Ol.Num(t1, h, u)) : U32}; Me.numbers.num(Ol.Zeros(t2), t1, h, u, c0, d, hu, Ol.zeros.fine(t2, Ol.cuts.fine(es, g, s1, fr)))) : {Ol.Num(Ol.Now(es, ms), h, u) == Me.Got(Lk.Member.obj(Ol.Then(E.Edited(es, h), Ol.Get(ms, h))), Ol.At0(E.in.cuts(es, h, u, c0)), Ob.Fns.at(Lk.Member.fns(Ol.Then(E.Edited(es, h), Ol.Get(ms, h))), u)) : U32}}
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
      +t5 = Spot(deep, x, v, c, z)
      +rl = given.rel(deep, t, cs, y, v, b, c, U32.inc(b), U32.inc(c), z, turn(Nat.is_eq(n, 0n), deep, g, n, y, v, t, h, u, c0, dp, r1, en, {==}, st), tot.le(deep, g, b, y, t, h, u, c0, dp, r1), tot.le(deep, g2, c, v, x, h, u, c0, dp, r2))
      +tf = Pu.tree.fine(deep, x, U32.to_nat(c), 0n, v, deep, g2, c, 0n, s2, Pa.right.good(deep, g2, c, v, x, r2), Pa.right.sound(deep, g2, c, v, x, r2))
      +fi = Pu.tree.puts(deep, t, x, cs, 0, v, Lk.Part.puts(Lk.Part{U32.inc(b), Lk.Layout.at(y, b), Pu.Over(t)}, Lk.Part{U32.inc(c), Lk.Layout.at(v, c), Pu.Over(x)}, Nil{}), tf,
        part.fine(Lk.Part{U32.inc(b), Lk.Layout.at(y, b), Pu.Over(t)}, U32.inc(c), Lk.Layout.at(v, c), Pu.Over(x), Pu.over.fine(deep, x, U32.to_nat(c), v, Pa.right.good(deep, g2, c, v, x, r2), tf)))
      Equal.trans(U32, Me.Num(Lk.Members.numbers(ps, t3), h, u), Me.Got(Me.Its(t3, h), Me.Last(ps, z), t1), Number(t5),
        Me.numbers.num(ps, t3, h, u, c0, d, hu, fi),
        (%Equal.sym(G.Obj(), Me.Its(t3, h), G.Get(g2, h), Ol.old.obj(es, g, ms, h, d, gi, s1, fr, oo)) : {Me.Got(_, Me.Last(ps, z), t1) == Number(t5) : U32};
         {\{None: \{Some: +k => r3 => no2 => yes2 => K.none.some(U32, {Me.Got(G.Get(t2, h), Some{k}, t1) == 0 : U32}, k, r3); \{None: r3 => no2 => yes2 => (%{(%Ol.goes.if(E.Edited(es, h), es, g, Ol.Get(ms, h), h, u, c0, E.says(es, g, h, u, c0, fr), (%Ol.fun.next(es, g, h, u, c0, gi, fr) : {_ == None{} : E.One()}; no2({==})), e2 => (%none.spot(deep, g, b, y, y, t, h, u, c0, dp, r1, e2) : {Me.Num(ms, h, u) == Number(_) : U32}; on)) : {Ol.Num(t3, h, u) == _ : U32}; t4) : {Ol.Num(t3, h, u) == 0 : U32}} : {Me.Got(G.Get(t2, h), None{}, t1) == _ : U32}; Me.got.none(G.Get(t2, h), t1)); \{}}}; \{Some: +m3 => l2 => r3 => no2 => yes2 => (+i = {\{Some: _ => h2 => {==}; \{None: h2 => K.ft(K.Yes(False{}), h2({==})); \{}}} : @m2: E.One() -> @h2: ({m2 == None{} : E.One()} -> K.No(True{})) -> Ol.Is(m2)}(St.Fun(t2, h, u), e2 => K.none.some(U32, K.No(True{}), m3, Equal.sym(Re.Where(), Some{m3}, None{}, yes2(e2)))); close.some(l2, m3, Spot(deep, t, y, b, z), G.Get(t2, h), h, u, t1, r3, i, (%on : {t1 == _ : U32}; (%Ol.stays.if(E.Edited(es, h), es, g, Ol.Get(ms, h), h, u, c0, E.says(es, g, h, u, c0, fr), (%Ol.fun.next(es, g, h, u, c0, gi, fr) : Ol.Is(_); i)) : {Ol.Num(t3, h, u) == _ : U32}; t4)))); \{}}} : @w22: Re.Where() -> @+l2: Re.Where() -> @r3: Re.Rel(l2, w22, Spot(deep, t, y, b, z)) -> @no2: ({w22 == None{} : Re.Where()} -> {St.Fun(t2, h, u) == None{} : E.One()}) -> @yes2: ({St.Fun(t2, h, u) == None{} : E.One()} -> {w22 == None{} : Re.Where()}) -> {Me.Got(G.Get(t2, h), l2, t1) == Number(w22) : U32}}(t5, Me.Last(ps, z), rl, e => spot.none(deep, g2, c, v, v, x, h, u, c0, dp, r2, e), e => none.spot(deep, g2, c, v, v, x, h, u, c0, dp, r2, e))))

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
      %Equal.sym(Re.Where(), W.TAt(1n+e, t, a, y, z), None{}, tat.nil(1n+e, a, y, z)) : {St.Parts.where(r, z) == E.First(U32, _, St.Parts.where(r, z)) : Re.Where()}
      {==}
    case 1n++e Lk.Pages.page{+s, +q}:
      (e1, _) = g
      K.ft({St.Parts.where(Lk.Pages.parts(1n+e, t, a, y, r), z) == E.First(U32, W.TAt(1n+e, t, a, y, z), St.Parts.where(r, z)) : Re.Where()},
        (%e1 : {Page.is(t) == Page.is(_) : Bool}; {==}))
    case 1n++e Lk.Pages.node{_, +lo, +hi}:
      (_, g1) = g
      (gl, gh) = g1
      -t5 = St.Parts.where(r, z)
      +t4 = W.TAt(e, lo, a, y, z)
      +b = U32.add(a, U32.shln(1, e))
      -t3 = W.TAt(e, hi, b, y, z)
      +t2 = Lk.Pages.parts(e, hi, b, y, r)
      -t1 = E.First(U32, E.First(U32, t4, t3), t5)
      Equal.trans(Re.Where(), St.Parts.where(Lk.Pages.parts(e, lo, a, y, t2), z), E.First(U32, t4, St.Parts.where(t2, z)),
        t1,
        parts.tree(e, lo, n, p, a, y, v, deep, t2, z, gl),
        (%Equal.sym(Re.Where(), St.Parts.where(t2, z), E.First(U32, t3, t5), parts.tree(e, hi, Nat.sub(n, Lk.Pages.half(e)), Nat.add(p, R.Two(e)), b, y, v, deep, r, z, gh)) :
          {E.First(U32, t4, _) == t1 : Re.Where()};
         {\{Some: _ => {==}; \{None: {==}; \{}}} : @m2: Re.Where() -> {E.First(U32, m2, E.First(U32, t3, t5)) == E.First(U32, E.First(U32, m2, t3), t5) : Re.Where()}}(t4)))

# FACT: each home has its object after a step, when it had it before
def step.obj(o: Lk.Linked, +deep: Nat, +rt: Ob.Obj, +es: List<&2, Lk.Edit>, +g: G.Reg(), +h: Nt.Home, +dp: Hs.Deep(deep), +d: Ol.Def(h), +gi: G.Is(g), +fr: E.Fair(es, g), +st: K.Yes(Mk.Starts(o, rt, es)), +p: St.Paged(deep, g, o),
  +so: K.Yes(N.fits(27n, Lk.Linked.count(o))), +few: K.Yes(N.fits(27n, Lk.Linked.count(Lk.Linked.edited(o, rt, es)))), +oo: {Me.Its(Lk.Linked.members(o), h) == G.Get(g, h) : G.Obj()}) ->
  {Me.Its(Lk.Linked.members(Lk.Step.linked(Lk.Step.on(o, Lk.Linked.edited(o, rt, es), es, deep))), h) == G.Get(G.Reg.edits(es, g), h) : G.Obj()}:
  match o:
    case Lk.Linked{+old, +ms, +ls, +n, +t}:
      +l = {o : Lk.Linked}
      +m = Lk.Edits.count(es, n)
      +g2 = G.Reg.edits(es, g)
      +en = Sp.paged.count(deep, g, l, p)
      +em = Co.edits.count(es, g, n, gi, fr, en)
      +b = Sp.Wide(n)
      +c = Sp.Wide(m)
      +t1 = Lk.Pages.changes(t, b, c, Lk.Edits.cuts(es), Lk.Edits.sets(es), deep)
      +y = Sp.layout.of(old, n)
      +v = Sp.layout.of(rt, m)
      +t2 = Given(deep, t, t1, y, v, b, c, U32.inc(b), U32.inc(c))
      +rv = Sp.turned(deep, g, n, y, v, t, st, Sp.paged.right(deep, g, l, p))
      +r2 = Pa.new.right(deep, g, b, c, v, t, es, dp, rv, gi, fr, Sp.room.of(St.Count(g2), m, em, few))
      %Ol.old.obj(es, g, ms, h, d, gi, small.of(g, n, en, so), fr, oo) : {Me.Its(Lk.Members.numbers(t2, Ol.Now(es, ms)), h) == _ : G.Obj()}
      Me.numbers.obj(t2, Ol.Now(es, ms), h, d, (+x = Pa.New(deep, b, c, v, t, es); +tf = Pu.tree.fine(deep, x, U32.to_nat(c), 0n, v, deep, g2, c, 0n, small.of(g2, m, em, few), Pa.right.good(deep, g2, c, v, x, r2), Pa.right.sound(deep, g2, c, v, x, r2)); Pu.tree.puts(deep, t, x, t1, 0, v, Lk.Part.puts(Lk.Part{U32.inc(b), Lk.Layout.at(y, b), Pu.Over(t)}, Lk.Part{U32.inc(c), Lk.Layout.at(v, c), Pu.Over(x)}, Nil{}), tf, part.fine(Lk.Part{U32.inc(b), Lk.Layout.at(y, b), Pu.Over(t)}, U32.inc(c), Lk.Layout.at(v, c), Pu.Over(x), Pu.over.fine(deep, x, U32.to_nat(c), v, Pa.right.good(deep, g2, c, v, x, r2), tf)))))

# The place of a function among the parts
# ---------------------------------------

def free.none(n: Nat, +i: U32, +z: Lk.Func) -> {St.Slots.where(Lk.Slots.free(n, Nil{}), i, z) == None{} : Re.Where()}:
  match n:
    case 0n:
      {==}
    case 1n++m:
      free.none(m, U32.inc(i), z)

# the runtime has no function of another home
def rt.none(bs: List<&2, Ob.Body>, +n: Nat, +m: Nat, +i: U32, +z: Lk.Func, +e: K.No(Cmp.is_eq(Lk.Home.cmp(F.H(z), Nt.Home.rt{})))) -> {St.Slots.where(Lk.Funcs.slots(F.Fns.of(bs, Nt.Home.rt{}, n, Nil{}), Lk.Slots.free(m, Nil{})), i, z) == None{} : Re.Where()}:
  match bs:
    case Nil{}:
      free.none(m, i, z)
    case Con{+b, +rest}:
      %Equal.sym(Bool, Cmp.is_eq(Lk.Func.cmp(z, F.Fn(Nt.Home.rt{}, n, b))), False{}, E.ne.h(z, F.Fn(Nt.Home.rt{}, n, b), e)) :
        {St.Where.if(_, i, St.Slots.where(Lk.Funcs.slots(F.Fns.of(rest, Nt.Home.rt{}, 1n+n, Nil{}), Lk.Slots.free(m, Nil{})), U32.inc(i), z)) == None{} : Re.Where()}
      rt.none(rest, 1n+n, m, U32.inc(i), z, e)

def def.not.rt(h: Nt.Home, d: Ol.Def(h)) -> K.No(Cmp.is_eq(Lk.Home.cmp(h, Nt.Home.rt{}))):
  match h:
    case Nt.Home.def{Nt.Side.call{}, _}:
      {==}
    case Nt.Home.def{Nt.Side.value{}, _}:
      {==}
    case Nt.Home.def{Nt.Side.tree{}, _}:
      {==}
    case Nt.Home.rt{}:
      K.ff(K.No(Cmp.is_eq(Lk.Home.cmp(h, h))), d)

def runtime.none(+rt: Ob.Obj, +z: Lk.Func, +e: K.No(Cmp.is_eq(Lk.Home.cmp(F.H(z), Nt.Home.rt{})))) -> {St.Slots.where(Lk.Runtime.slots(rt), 0, z) == None{} : Re.Where()}:
  +m = Lk.Runtime.free(Lk.Obj.count(rt))
  %Equal.sym(F.Fns(), Lk.Home.funcs(Nt.Home.rt{}, rt, Nil{}), F.of.bodies(rt), F.home.funcs(Nt.Home.rt{}, rt, Nil{})) : {St.Slots.where(Lk.Funcs.slots(_, Lk.Slots.free(m, Nil{})), 0, z) == None{} : Re.Where()}
  rt.none(Lk.Obj.bodies(rt), 0n, m, 0, z, e)

# the parts but for the runtime's
def Tail(+deep: Nat, +l: Lk.Linked) -> List<&2, Lk.Part>:
  Lk.Pages.parts(deep, Lk.Linked.pages(l), 0, Lk.Linked.layout(l), [Lk.Linked.over(l)])

def number.where(+deep: Nat, +l: Lk.Linked, +z: Lk.Func, +e: K.No(Cmp.is_eq(Lk.Home.cmp(F.H(z), Nt.Home.rt{}))), +g: R.Good(deep, U32.to_nat(Lk.Linked.width(l)), 0n, Lk.Linked.layout(l), deep, Lk.Linked.pages(l))) ->
  {Number(Nums(deep, l, z)) == Maybe.default(&2, U32, St.Parts.where(Con{Lk.Linked.first(l), Tail(deep, l)}, z), 0) : U32}:
  -t3 = Nums(deep, l, z)
  -t2 = St.Parts.where(Tail(deep, l), z)
  %Equal.sym(Re.Where(), St.Slots.where(Te.slots.runtime(l), 0, z), None{}, runtime.none(Lk.Linked.runtime(l), z, e)) : {Number(t3) == Maybe.default(&2, U32, E.First(U32, _, t2), 0) : U32}
  %Equal.sym(Re.Where(), t2, t3, (+y = Lk.Linked.layout(l); +t = Lk.Linked.pages(l); +t1 = St.Slots.where(Pu.Over(t), Lk.Layout.at(y, Lk.Linked.width(l)), z); Equal.trans(Re.Where(), t2, E.First(U32, W.TAt(deep, t, 0, y, z), St.Parts.where([Lk.Linked.over(l)], z)), t3, parts.tree(deep, t, U32.to_nat(Lk.Linked.width(l)), 0n, 0, y, y, deep, [Lk.Linked.over(l)], z, g), (%Equal.sym(Re.Where(), E.First(U32, t1, None{}), t1, E.or.none(U32, t1)) : {E.First(U32, W.TAt(deep, t, 0, y, z), _) == t3 : Re.Where()}; {==})))) : {Number(t3) == Maybe.default(&2, U32, _, 0) : U32}
  {==}

# FACT: the number of a function is that of its slot among the parts
def nums.where(+l: Lk.Linked, +z: Lk.Func, +e: K.No(Cmp.is_eq(Lk.Home.cmp(F.H(z), Nt.Home.rt{}))), +g: R.Good(Lk.Pages.depth(), U32.to_nat(Lk.Linked.width(l)), 0n, Lk.Linked.layout(l), Lk.Pages.depth(), Lk.Linked.pages(l))) -> {Number(Nums(Lk.Pages.depth(), l, z)) == St.Where(l, z) : U32}:
  Equal.trans(U32, Number(Nums(Lk.Pages.depth(), l, z)), Maybe.default(&2, U32, St.Parts.where(Con{Lk.Linked.first(l), Tail(Lk.Pages.depth(), l)}, z), 0), St.Where(l, z), number.where(Lk.Pages.depth(), l, z, e, g), {==})

# A program from nothing
# ----------------------

def empty.obj(h: Nt.Home) -> {Me.Its(Lk.Linked.members(Lk.Linked.empty()), h) == G.Get(Nil{}, h) : G.Obj()}:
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
  %Equal.sym(Re.Where(), Nums(deep, l, F.Fn(h, u, c)), None{},
      none.spot(deep, Nil{}, Lk.Linked.width(l), Lk.Linked.layout(l), Lk.Linked.layout(l), Lk.Linked.pages(l), h, u, c, dp, Sp.paged.right(deep, Nil{}, l, Sp.empty.paged(deep)), {==})) : {Me.Num(Lk.Linked.members(l), h, u) == Number(_) : U32}
  {\{Nt.Home.def: \{Nt.Side.call: _ => {==}; \{Nt.Side.value: _ => {==}; \{Nt.Side.tree: _ => {==}; \{}}}}; \{Nt.Home.rt: {==}; \{}}} : @h2: Nt.Home -> {Me.Num(Lk.Linked.members(Lk.Linked.empty()), h2, u) == 0 : U32}}(h)

# the program of the homes ps, for any depth
def From(+rt: Ob.Obj, +ps: List<&2, Nb.Part>, +deep: Nat) -> Lk.Linked:
  Lk.Step.linked(Lk.Step.on(Lk.Linked.empty(), Lk.Linked.edited(Lk.Linked.empty(), rt, Nb.Parts.edits(ps)), Nb.Parts.edits(ps), deep))

def linked.from(+rt: Ob.Obj, +ps: List<&2, Nb.Part>) -> {Nb.Parts.linked(rt, ps) == From(rt, ps, Lk.Pages.depth()) : Lk.Linked}:
  Equal.trans(Lk.Linked, Nb.Parts.linked(rt, ps), Te.linked.on(rt, ps), From(rt, ps, Lk.Pages.depth()), Mk.parts(rt, ps), {==})

def Fresh(+rt: Ob.Obj, +ps: List<&2, Nb.Part>) -> Data:
  K.Yes(N.fits(27n, Lk.Linked.count(Lk.Linked.edited(Lk.Linked.empty(), rt, Nb.Parts.edits(ps)))))

def fresh.of(+rt: Ob.Obj, +ps: List<&2, Nb.Part>, fits: K.Yes(Te.fits.linked(rt, ps))) -> Fresh(rt, ps):
  %Ne.step.count(Lk.Linked.empty(), Lk.Linked.edited(Lk.Linked.empty(), rt, Nb.Parts.edits(ps)), Nb.Parts.edits(ps), Lk.Pages.depth()) : K.Yes(N.fits(27n, _))
  %Mk.parts(rt, ps) : K.Yes(N.fits(27n, Lk.Linked.count(_)))
  Fi.fits.count(Nb.Parts.linked(rt, ps), fits)

def num.of(h: Nt.Home, -l: Lk.Linked, -u: Nat, d: Ol.Def(h)) -> {Me.Num(Lk.Linked.members(l), h, u) == Nb.Num.fn(l, h, u) : U32}:
  match h:
    case Nt.Home.def{_, _}:
      {==}
    case Nt.Home.rt{}:
      K.ff({Me.Num(Lk.Linked.members(l), h, u) == Nb.Num.fn(l, h, u) : U32}, d)
