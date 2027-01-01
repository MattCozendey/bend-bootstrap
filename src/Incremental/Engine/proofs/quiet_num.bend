# The host: functions that have not moved
# =======================================
#
# A step from the program before it gives a function another number only by a put, or when
# it cuts the function (stays).

import Base
import ../../../Shared/proofs/list.bend as Ls
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ../../../Targets/Wasm/Link/numbers.bend as Nb
import ../../../Targets/Wasm/Link/proofs/num_func.bend as F
import ../../../Targets/shared/proofs/registry.bend as G
import ../../../Targets/Wasm/Link/proofs/num_edit.bend as E
import ../../../Targets/Wasm/Link/proofs/num_hash.bend as Hs
import ../../../Targets/Wasm/Link/proofs/num_mem.bend as Me
import ../../../Targets/Wasm/Link/proofs/num_rel.bend as Re
import ../../../Targets/Wasm/Link/proofs/num_old.bend as Ol
import ../../../Targets/Wasm/Link/proofs/num_count.bend as Co
import ../../../Targets/Wasm/Link/proofs/num_pages.bend as Pa
import ../../../Targets/Wasm/Link/proofs/num_state.bend as Sa
import ../../../Targets/Wasm/Link/proofs/num_made.bend as Mk
import ../../../Targets/Wasm/Link/proofs/num_step.bend as Sp
import ../../../Targets/Wasm/Link/proofs/num_new.bend as Ne
import ../../../Targets/Wasm/Link/proofs/num_whole.bend as W
import ../../../Targets/Wasm/Link/proofs/num_members.bend as Mb
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ./turns.bend as Tn
import ./laws.bend as La
import ./link_laws.bend as Li
import ./turn_homes.bend as Th
import ./host_turn.bend as T
import ./host_good.bend as Gd
import ../../../Targets/shared/backend.bend as Be
import ../../../Targets/shared/homes.bend as Hm
import ../../../Shared/proofs/nums.bend as Nu
import ../../../Targets/shared/proofs/turns.bend as Tu

# One step
# --------

# the new number of a function, its place now and its place before
def step.rel(o: Lk.Linked, +deep: Nat, +rt: Ob.Obj, +es: List<&2, Be.Edit<Ob.Obj>>, +g: G.Reg(Ob.Obj), +h: Nt.Home, +u: Nat, +c0: Ob.Body, +dp: Hs.Deep(deep), +gi: G.Is(Ob.Obj, g), +fr: Tu.Fair(Ob.Obj, es, g), +st: {Mk.Starts(o, rt, es) == True{} : Bool}, +p: Sa.Paged(deep, g, o),
  +few: {N.fits(Nu.n27(), Lk.Linked.count(Lk.Linked.edited(o, rt, es))) == True{} : Bool}) ->
  Re.Rel(Me.Last(T.Ps(o, rt, es, deep), F.Fn(h, u, c0)), Mb.Nums(deep, Lk.Step.linked(Lk.Step.on(o, Lk.Linked.edited(o, rt, es), es, deep)), F.Fn(h, u, c0)), Mb.Nums(deep, o, F.Fn(h, u, c0))):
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
      +r1 = Sp.paged.right(deep, g, l, p)
      +rv = Sp.turned(deep, g, n, y, v, t, st, r1)
      +r2 = Pa.new.right(deep, g, b, c, v, t, es, dp, rv, gi, fr, Sp.room.of(Sa.Count(g2), m, em, few))
      Mb.given.rel(deep, t, Lk.Pages.changes(t, b, c, Lk.Edits.cuts(es), Lk.Edits.sets(es), deep), y, v, b, c, U32.inc(b), U32.inc(c), F.Fn(h, u, c0), Mb.turn(Nat.is_eq(n, 0n), deep, g, n, y, v, t, h, u, c0, dp, r1, en, {==}, st), Mb.tot.le(deep, g, b, y, t, h, u, c0, dp, r1), Mb.tot.le(deep, g2, c, v, Pa.New(deep, b, c, v, t, es), h, u, c0, dp, r2))

# Functions that are gone
# -----------------------

def late.false(b: Bool, -m: E.One(), e: {b == False{} : Bool}, h: {E.Late(b, m) == None{} : E.One()}) -> {m == None{} : E.One()}:
  match b:
    case True{}:
      K.ft({m == None{} : E.One()}, e)
    case False{}:
      h

# the object p has no function u, so u is past its functions
def past.of(p: Maybe<&2, Ob.Obj>, +h: Nt.Home, +u: Nat, e: {E.Of(p, h, u) == None{} : E.One()}) -> {Nat.is_lt(u, Lk.Maybe.count(p)) == False{} : Bool}:
  match p:
    case None{}:
      K.lt.none(u)
    case Some{+q}:
      %E.count.len(q) : {Nat.is_lt(u, _) == False{} : Bool}
      Ls.get.past(Ob.Body, Lk.Obj.bodies(q), u, Pa.its.none(List.get(&2, Ob.Body, Lk.Obj.bodies(q), u), h, u, e))

# m: the edit of the home h
def gone.if(m: Maybe<&2, Be.Edit<Ob.Obj>>, +es: List<&2, Be.Edit<Ob.Obj>>, +g: G.Reg(Ob.Obj), +h: Nt.Home, +u: Nat, +c: Ob.Body, +gi: G.Is(Ob.Obj, g), s: E.Says(es, g, h, u, c, m), +e: {Sa.Fun(G.Reg.edits(Ob.Obj, es, g), h, u) == None{} : E.One()}, +n: {E.In(Lk.Edits.cuts(es), F.Fn(h, u, c)) == None{} : E.One()}) ->
  {Sa.Fun(g, h, u) == None{} : E.One()}:
  match m:
    case None{}:
      (_, s1) = s
      (_, a) = s1
      (%a : {E.Of(_, h, u) == None{} : E.One()}; %G.edits.get(Ob.Obj, es, g, h, gi) : {E.Of(_, h, u) == None{} : E.One()}; e)
    case Some{Be.Edit{_, +o, +p}}:
      (_, s1) = s
      (c1, s2) = s1
      (a, b) = s2
      %Equal.sym(Maybe<&2, Ob.Obj>, G.Get(Ob.Obj, g, h), o, b) : {E.Of(_, h, u) == None{} : E.One()}
      late.false(Nat.is_lt(u, Lk.Maybe.count(p)), E.Of(o, h, u), past.of(p, h, u, (%a : {E.Of(_, h, u) == None{} : E.One()}; %G.edits.get(Ob.Obj, es, g, h, gi) : {E.Of(_, h, u) == None{} : E.One()}; e)), (%c1 : {_ == None{} : E.One()}; n))

# FACT: a function that is not there after some edits, and was not cut, was not there before
def gone(+es: List<&2, Be.Edit<Ob.Obj>>, +g: G.Reg(Ob.Obj), +h: Nt.Home, +u: Nat, +c: Ob.Body, +gi: G.Is(Ob.Obj, g), +fr: Tu.Fair(Ob.Obj, es, g), +e: {Sa.Fun(G.Reg.edits(Ob.Obj, es, g), h, u) == None{} : E.One()}, +n: {E.In(Lk.Edits.cuts(es), F.Fn(h, u, c)) == None{} : E.One()}) -> {Sa.Fun(g, h, u) == None{} : E.One()}:
  gone.if(Tu.Edited(Ob.Obj, es, h), es, g, h, u, c, gi, E.says(es, g, h, u, c, fr), e, n)

# Turns
# -----

# the turn t after ts, whose step starts from the program before it, with the functions that
# get a number in it
def Puts(+deep: Nat, +t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj)) -> List<&2, Lk.Put>:
  T.Ps(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), deep)

def kept.starts(-deep: Nat, -t: Tn.Turn(Ob.Obj, Ob.Obj), -ts: Tn.Turns(Ob.Obj, Ob.Obj), k: T.Kept(deep, t, ts)) -> {Mk.Starts(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t)) == True{} : Bool}:
  (a, _) = k
  a

def kept.goes(-deep: Nat, -t: Tn.Turn(Ob.Obj, Ob.Obj), -ts: Tn.Turns(Ob.Obj, Ob.Obj), k: T.Kept(deep, t, ts)) -> T.Goes(deep, t, ts, Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t)):
  (_, k1) = k
  (_, a) = k1
  a

# the program after it
def kept.linked(+deep: Nat, +t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), g: T.Goes(deep, t, ts, Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t))) ->
  {Lk.Step.linked(Lk.Step.on(Tn.Turns.linked(ts), Lk.Linked.edited(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t)), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), deep)) == Tn.Turns.linked(Con{t, ts}) : Lk.Linked}:
  %T.now.is(t, ts) : {Lk.Step.linked(Lk.Step.on(Tn.Turns.linked(ts), Lk.Linked.edited(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t)), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), deep)) == _ : Lk.Linked}
  Equal.cong(Lk.Step, Lk.Linked, s => Lk.Step.linked(s), Lk.Step.on(Tn.Turns.linked(ts), Lk.Linked.edited(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t)), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), deep), Lk.Linked.step(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t)),
    Equal.sym(Lk.Step, Lk.Linked.step(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t)), Lk.Step.on(Tn.Turns.linked(ts), Lk.Linked.edited(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t)), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), deep), g))

def edited.few(+deep: Nat, +t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), g: T.Goes(deep, t, ts, Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t)), f: Li.Few(Tn.Turns.linked(Con{t, ts}))) -> Li.Few(Lk.Linked.edited(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t))):
  %Ne.step.count(Tn.Turns.linked(ts), Lk.Linked.edited(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t)), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), deep) : {N.fits(Nu.n27(), _) == True{} : Bool}
  %Equal.sym(Lk.Linked, Lk.Step.linked(Lk.Step.on(Tn.Turns.linked(ts), Lk.Linked.edited(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t)), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), deep)), Tn.Turns.linked(Con{t, ts}), kept.linked(deep, t, ts, g)) : {N.fits(Nu.n27(), Lk.Linked.count(_)) == True{} : Bool}
  f

# the turn t after u and ts
def turn.rel(+deep: Nat, +ed: T.Is(deep), +t: Tn.Turn(Ob.Obj, Ob.Obj), +u: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +r: Tn.Right(Con{t, Con{u, ts}}), +k: T.Kept(deep, t, Con{u, ts}), +h: Nt.Home, +w: Nat, +c: Ob.Body) ->
  Re.Rel(Me.Last(Puts(deep, t, Con{u, ts}), F.Fn(h, w, c)), Mb.Nums(deep, Tn.Turns.linked(Con{t, Con{u, ts}}), F.Fn(h, w, c)), Mb.Nums(deep, Tn.Turns.linked(Con{u, ts}), F.Fn(h, w, c))):
  +us = {Con{u, ts} : Tn.Turns(Ob.Obj, Ob.Obj)}
  +g = kept.goes(deep, t, Con{u, ts}, k)
  +ok = Gd.good.of(u, ts, deep, ed, Gd.right.before(t, Con{u, ts}, r))
  %kept.linked(deep, t, Con{u, ts}, g) : Re.Rel(Me.Last(Puts(deep, t, Con{u, ts}), F.Fn(h, w, c)), Mb.Nums(deep, _, F.Fn(h, w, c)), Mb.Nums(deep, Tn.Turns.linked(Con{u, ts}), F.Fn(h, w, c)))
  step.rel(Tn.Turns.linked(Con{u, ts}), deep, Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{u, ts}), h, w, c, Gd.g.deep(deep, Tn.Turns.linked(Con{u, ts}), Tn.Turn.runtime(Ob.Obj, Ob.Obj, u), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{u, ts}), ok), Th.turns.is(Con{u, ts}), Gd.right.fair(t, Con{u, ts}, r), kept.starts(deep, t, Con{u, ts}, k), Gd.g.paged(deep, Tn.Turns.linked(Con{u, ts}), Tn.Turn.runtime(Ob.Obj, Ob.Obj, u), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{u, ts}), ok), edited.few(deep, t, Con{u, ts}, g, Gd.few(t, Con{u, ts}, r)))

def all.where(+deep: Nat, +l: Lk.Linked, +z: Lk.Func, +e: {Cmp.is_eq(Hm.Home.cmp(F.H(z), Nt.Home.rt{})) == False{} : Bool}, +g: W.Good(deep, l)) -> {Maybe.default(&2, U32, Sa.Parts.where(W.All(deep, l), z), 0) == Mb.Number(Mb.Nums(deep, l, z)) : U32}:
  Equal.sym(U32, Mb.Number(Mb.Nums(deep, l, z)), Maybe.default(&2, U32, Sa.Parts.where(W.All(deep, l), z), 0), Mb.number.where(deep, l, z, e, g))

# the number of a function is that of its place
def num.at(+deep: Nat, +ed: T.Is(deep), +t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +r: Tn.Right(Con{t, ts}), +h: Nt.Home, +d: Ol.Def(h), +w: Nat, +low: Ol.Fits(w), +c: Ob.Body) -> {Nb.Num.fn(Tn.Turns.linked(Con{t, ts}), h, w) == Mb.Number(Mb.Nums(deep, Tn.Turns.linked(Con{t, ts}), F.Fn(h, w, c))) : U32}:
  +l = Tn.Turns.linked(Con{t, ts})
  +z = F.Fn(h, w, c)
  +ok = Gd.good.of(t, ts, deep, ed, r)
  Equal.trans(U32, Nb.Num.fn(Tn.Turns.linked(Con{t, ts}), h, w), Maybe.default(&2, U32, Sa.Parts.where(W.All(deep, Tn.Turns.linked(Con{t, ts})), F.Fn(h, w, c)), 0), Mb.Number(Mb.Nums(deep, Tn.Turns.linked(Con{t, ts}), F.Fn(h, w, c))), Gd.number.of(t, ts, deep, ed, r, h, d, w, c, low),
    all.where(deep, l, z, Mb.def.not.rt(h, d), Gd.g.good(deep, l, Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), ok)))

def stays.if(n2: Re.Where(), +n1: Re.Where(), r: Re.Rel(None{}, n2, n1), no: {n2 == None{} : Re.Where()} -> {n1 == None{} : Re.Where()}) -> {Mb.Number(n2) == Mb.Number(n1) : U32}:
  match n2:
    case None{}:
      %Equal.sym(Re.Where(), n1, None{}, no({==})) : {Mb.Number(None{}) == Mb.Number(_) : U32}
      {==}
    case Some{+i}:
      %Equal.sym(Re.Where(), n1, Some{i}, r) : {i == Mb.Number(_) : U32}
      {==}

# a function without a place is not in the program, and the other way round
def place.none(+deep: Nat, +ed: T.Is(deep), +t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +r: Tn.Right(Con{t, ts}), +h: Nt.Home, +w: Nat, +c: Ob.Body, e: {Mb.Nums(deep, Tn.Turns.linked(Con{t, ts}), F.Fn(h, w, c)) == None{} : Re.Where()}) -> {Sa.Fun(Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), h, w) == None{} : E.One()}:
  +l = Tn.Turns.linked(Con{t, ts})
  +g = Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts})
  +ok = Gd.good.of(t, ts, deep, ed, r)
  Mb.spot.none(deep, g, Lk.Linked.width(l), Lk.Linked.layout(l), Lk.Linked.layout(l), Lk.Linked.pages(l), h, w, c, Gd.g.deep(deep, l, Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), g, ok), Sp.paged.right(deep, g, l, Gd.g.paged(deep, l, Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), g, ok)), e)

def none.place(+deep: Nat, +ed: T.Is(deep), +t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +r: Tn.Right(Con{t, ts}), +h: Nt.Home, +w: Nat, +c: Ob.Body, e: {Sa.Fun(Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), h, w) == None{} : E.One()}) -> {Mb.Nums(deep, Tn.Turns.linked(Con{t, ts}), F.Fn(h, w, c)) == None{} : Re.Where()}:
  +l = Tn.Turns.linked(Con{t, ts})
  +g = Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts})
  +ok = Gd.good.of(t, ts, deep, ed, r)
  Mb.none.spot(deep, g, Lk.Linked.width(l), Lk.Linked.layout(l), Lk.Linked.layout(l), Lk.Linked.pages(l), h, w, c, Gd.g.deep(deep, l, Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), g, ok), Sp.paged.right(deep, g, l, Gd.g.paged(deep, l, Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), g, ok)), e)

# FACT: a function that got no number and was not cut has the number that it had
def stays(+deep: Nat, +ed: T.Is(deep), +t: Tn.Turn(Ob.Obj, Ob.Obj), +u: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +r: Tn.Right(Con{t, Con{u, ts}}), +k: T.Kept(deep, t, Con{u, ts}), +h: Nt.Home, +d: Ol.Def(h), +w: Nat, +low: Ol.Fits(w), +c: Ob.Body,
  +nl: {Me.Last(Puts(deep, t, Con{u, ts}), F.Fn(h, w, c)) == None{} : Re.Where()}, +nc: {E.In(Lk.Edits.cuts(Tn.Turn.edits(Ob.Obj, Ob.Obj, t)), F.Fn(h, w, c)) == None{} : E.One()}) -> {Nb.Num.fn(Tn.Turns.linked(Con{t, Con{u, ts}}), h, w) == Nb.Num.fn(Tn.Turns.linked(Con{u, ts}), h, w) : U32}:
  +l = Tn.Turns.linked(Con{t, Con{u, ts}})
  +o = Tn.Turns.linked(Con{u, ts})
  +z = F.Fn(h, w, c)
  +q = Gd.right.before(t, Con{u, ts}, r)
  Equal.trans(U32, Nb.Num.fn(l, h, w), Mb.Number(Mb.Nums(deep, l, z)), Nb.Num.fn(o, h, w), num.at(deep, ed, t, Con{u, ts}, r, h, d, w, low, c),
    Equal.trans(U32, Mb.Number(Mb.Nums(deep, l, z)), Mb.Number(Mb.Nums(deep, o, z)), Nb.Num.fn(o, h, w),
      stays.if(Mb.Nums(deep, l, z), Mb.Nums(deep, o, z), (%nl : Re.Rel(_, Mb.Nums(deep, l, z), Mb.Nums(deep, o, z)); turn.rel(deep, ed, t, u, ts, r, k, h, w, c)), e => none.place(deep, ed, u, ts, q, h, w, c, gone(Tn.Turn.edits(Ob.Obj, Ob.Obj, t), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{u, ts}), h, w, c, Th.turns.is(Con{u, ts}), Gd.right.fair(t, Con{u, ts}, r), place.none(deep, ed, t, Con{u, ts}, r, h, w, c, e), nc))),
      Equal.sym(U32, Nb.Num.fn(o, h, w), Mb.Number(Mb.Nums(deep, o, z)), num.at(deep, ed, u, ts, q, h, d, w, low, c))))
