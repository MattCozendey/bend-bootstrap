# The host: functions that have not moved
# =======================================
#
# A step from the program before it gives a function another number only by a put, or when
# it cuts the function (stays).

import Base
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Wasm/Object/impl.bend as Ob
import ../../../Compiler/Wasm/Link/impl.bend as Lk
import ../../../Compiler/Wasm/Link/numbers.bend as Nb
import ../../../Compiler/Wasm/Link/proofs/num_func.bend as F
import ../../../Compiler/Wasm/Link/proofs/num_reg.bend as G
import ../../../Compiler/Wasm/Link/proofs/num_edit.bend as E
import ../../../Compiler/Wasm/Link/proofs/num_hash.bend as Hs
import ../../../Compiler/Wasm/Link/proofs/num_mem.bend as Me
import ../../../Compiler/Wasm/Link/proofs/num_rel.bend as Re
import ../../../Compiler/Wasm/Link/proofs/num_old.bend as Ol
import ../../../Compiler/Wasm/Link/proofs/num_count.bend as Co
import ../../../Compiler/Wasm/Link/proofs/num_pages.bend as Pa
import ../../../Compiler/Wasm/Link/proofs/num_state.bend as Sa
import ../../../Compiler/Wasm/Link/proofs/num_made.bend as Mk
import ../../../Compiler/Wasm/Link/proofs/num_step.bend as Sp
import ../../../Compiler/Wasm/Link/proofs/num_new.bend as Ne
import ../../../Compiler/Wasm/Link/proofs/num_whole.bend as W
import ../../../Compiler/Wasm/Link/proofs/num_members.bend as Mb
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../impl.bend as En
import ./turns.bend as Tn
import ./laws.bend as La
import ./turn_homes.bend as Th
import ./host_turn.bend as T
import ./host_good.bend as Gd
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/arith.bend as A1
import ./prog_test.bend as Sprog_t
import ./host_fresh.bend as Shost_f
import ../../../Compiler/Wasm/Link/proofs/terms.bend as Te

# One step
# --------

# the new number of a function, its place now and its place before
def step.rel(o: Lk.Linked, +deep: Nat, +rt: Ob.Obj, +es: List<&2, Lk.Edit>, +g: G.Reg(), +h: Nt.Home, +u: Nat, +c0: Ob.Body, +dp: Hs.Deep(deep), +gi: G.Is(g), +fr: E.Fair(es, g), +st: K.Yes(Mk.Starts(o, rt, es)), +p: Sa.Paged(deep, g, o),
  +few: K.Yes(N.fits(27n, Lk.Linked.count(Lk.Linked.edited(o, rt, es))))) ->
  Re.Rel(Me.Last(T.Ps(o, rt, es, deep), F.Fn(h, u, c0)), Mb.Nums(deep, Lk.Step.linked(Lk.Step.on(o, Lk.Linked.edited(o, rt, es), es, deep)), F.Fn(h, u, c0)), Mb.Nums(deep, o, F.Fn(h, u, c0))):
  match o:
    case Lk.Linked{+old, +ms, +ls, +n, +t}:
      +l = {o : Lk.Linked}
      +m = Lk.Edits.count(es, n)
      +g2 = G.Reg.edits(es, g)
      +en = Sp.paged.count(deep, g, l, p)
      +em = Co.edits.count(es, g, n, gi, fr, en)
      +b = Sp.Wide(n)
      +c = Sp.Wide(m)
      +y = Sp.layout.of(old, n)
      +v = Sp.layout.of(rt, m)
      +r1 = Sp.paged.right(deep, g, l, p)
      +rv = Sp.turned(deep, g, n, y, v, t, st, r1)
      +r2 = Pa.new.right(deep, g, b, c, v, t, es, dp, rv, gi, fr, Sp.room.of(Sa.Count(g2), m, em, few))
      Mb.given.rel(deep, t, Lk.Pages.changes(t, b, c, Lk.Edits.cuts(es), Lk.Edits.sets(es), deep), y, v, b, c, U32.inc(b), U32.inc(c), F.Fn(h, u, c0),
        Mb.turn(Nat.is_eq(n, 0n), deep, g, n, y, v, t, h, u, c0, dp, r1, en, {==}, st), Mb.tot.le(deep, g, b, y, t, h, u, c0, dp, r1), Mb.tot.le(deep, g2, c, v, Pa.New(deep, b, c, v, t, es), h, u, c0, dp, r2))

def get.past(-A: Data, xs: List<&2, A>, u: Nat, e: {List.get(&2, A, xs, u) == None{} : Maybe<&2, A>}) -> K.No(Nat.is_lt(u, List.length(&2, A, xs))):
  match xs u:
    case Nil{} +v:
      A1.lt.none(v)
    case Con{+x, _} 0n:
      K.none.some(A, K.No(True{}), x, Equal.sym(Maybe<&2, A>, Some{x}, None{}, e))
    case Con{_, rest} 1n+v:
      get.past(A, rest, v, e)

# Turns
# -----

# the turn t after ts, whose step starts from the program before it, with the functions that
# get a number in it
def Puts(+deep: Nat, +t: Tn.Turn, +ts: Tn.Turns()) -> List<&2, Lk.Put>:
  T.Ps(Tn.Turns.linked(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t), deep)

# the program after it
def kept.linked(+deep: Nat, +t: Tn.Turn, +ts: Tn.Turns(), g: T.Goes(deep, t, ts, Tn.Turns.linked(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t))) ->
  {Lk.Step.linked(Lk.Step.on(Tn.Turns.linked(ts), Tn.edited.linked(ts, t), Tn.Turn.edits(t), deep)) == Tn.Turns.linked(Con{t, ts}) : Lk.Linked}:
  -t1 = Lk.Step.on(Tn.Turns.linked(ts), Tn.edited.linked(ts, t), Tn.Turn.edits(t), deep)
  %T.now.is(t, ts) : {Lk.Step.linked(t1) == _ : Lk.Linked}
  %Equal.sym(Lk.Step, Tn.step.linked(ts, t), t1, g) : {Lk.Step.linked(t1) == Lk.Step.linked(_) : Lk.Linked}
  {==}

# the number of a function is that of its place
def num.at(+deep: Nat, +ed: T.Is(deep), +t: Tn.Turn, +ts: Tn.Turns(), +r: Tn.Right(Con{t, ts}), +h: Nt.Home, +d: Ol.Def(h), +w: Nat, +low: Ol.Fits(w), +c: Ob.Body) -> {Nb.Num.fn(Tn.Turns.linked(Con{t, ts}), h, w) == Mb.Number(Mb.Nums(deep, Tn.Turns.linked(Con{t, ts}), F.Fn(h, w, c))) : U32}:
  +l = Tn.Turns.linked(Con{t, ts})
  +z = F.Fn(h, w, c)
  +ok = Gd.good.of(t, ts, deep, ed, r)
  %Equal.sym(U32, Mb.Number(Mb.Nums(deep, l, z)), Maybe.default(&2, U32, Sa.Parts.where(W.All(deep, l), z), 0), Mb.number.where(deep, l, z, Mb.def.not.rt(h, d), Gd.g.good(deep, l, Tn.Turn.runtime(t), Tn.Turns.homes(Con{t, ts}), ok))) : {Nb.Num.fn(Tn.Turns.linked(Con{t, ts}), h, w) == _ : U32}
  Gd.number.of(t, ts, deep, ed, r, h, d, w, c, low)

def stays.if(n2: Re.Where(), +n1: Re.Where(), r: Re.Rel(None{}, n2, n1), no: {n2 == None{} : Re.Where()} -> {n1 == None{} : Re.Where()}) -> {Mb.Number(n2) == Mb.Number(n1) : U32}:
  match n2:
    case None{}:
      %Equal.sym(Re.Where(), n1, n2, no({==})) : {Mb.Number(n2) == Mb.Number(_) : U32}
      {==}
    case Some{+i}:
      %Equal.sym(Re.Where(), n1, n2, r) : {i == Mb.Number(_) : U32}
      {==}

# FACT: a function that got no number and was not cut has the number that it had
def stays(+deep: Nat, +ed: T.Is(deep), +t: Tn.Turn, +u: Tn.Turn, +ts: Tn.Turns(), +r: Tn.Right(Con{t, Con{u, ts}}), +k: T.Kept(deep, t, Con{u, ts}), +h: Nt.Home, +d: Ol.Def(h), +w: Nat, +low: Ol.Fits(w), +c: Ob.Body,
  +nl: {Me.Last(Puts(deep, t, Con{u, ts}), F.Fn(h, w, c)) == None{} : Re.Where()}, +nc: {E.In(Lk.Edits.cuts(Tn.Turn.edits(t)), F.Fn(h, w, c)) == None{} : E.One()}) -> {Nb.Num.fn(Tn.Turns.linked(Con{t, Con{u, ts}}), h, w) == Nb.Num.fn(Tn.Turns.linked(Con{u, ts}), h, w) : U32}:
  -t6 = Tn.Turn.runtime(u)
  +t5 = Tn.Turn.runtime(t)
  +t4 = Sprog_t.turns.is(Con{u, ts})
  +t3 = Tn.Turn.edits(t)
  +t2 = Tn.Turns.homes(Con{u, ts})
  +t1 = Tn.Turns.linked(Con{u, ts})
  +l = Tn.Turns.linked(Con{t, Con{u, ts}})
  +o = t1
  +z = F.Fn(h, w, c)
  +q = Th.right.rest(t, Con{u, ts}, r)
  %Equal.sym(U32, Nb.Num.fn(o, h, w), Mb.Number(Mb.Nums(deep, o, z)), num.at(deep, ed, u, ts, q, h, d, w, low, c)) : {Nb.Num.fn(l, h, w) == _ : U32}
  %stays.if(Mb.Nums(deep, l, z), Mb.Nums(deep, o, z), (%nl : Re.Rel(_, Mb.Nums(deep, l, z), Mb.Nums(deep, o, z)); (+us = {Con{u, ts} : Tn.Turns()}; +g = Shost_f.kept.goes(deep, t, Con{u, ts}, k); +ok = Gd.good.of(u, ts, deep, ed, Th.right.rest(t, Con{u, ts}, r)); %kept.linked(deep, t, Con{u, ts}, g) : Re.Rel(Me.Last(Puts(deep, t, Con{u, ts}), F.Fn(h, w, c)), Mb.Nums(deep, _, F.Fn(h, w, c)), Mb.Nums(deep, t1, F.Fn(h, w, c))); step.rel(t1, deep, t5, t3, t2, h, w, c, Gd.g.deep(deep, t1, t6, t2, ok), t4, Th.right.fair(t, Con{u, ts}, r), {\{Tuple: a2 => _ => a2; \{}} : @k2: T.Kept(deep, t, Con{u, ts}) -> K.Yes(Mk.Starts(t1, t5, t3))}(k), Gd.g.paged(deep, t1, t6, t2, ok), (%Ne.step.count(t1, Lk.Linked.edited(t1, t5, t3), t3, deep) : K.Yes(N.fits(27n, _)); %Equal.sym(Lk.Linked, Lk.Step.linked(Lk.Step.on(t1, Lk.Linked.edited(t1, t5, t3), t3, deep)), Tn.Turns.linked(Con{t, Con{u, ts}}), kept.linked(deep, t, Con{u, ts}, g)) : K.Yes(N.fits(27n, Lk.Linked.count(_))); Gd.few(t, Con{u, ts}, r))))),
        +e => (+t7 = {(+l = Tn.Turns.linked(Con{t, Con{u, ts}}); +g = Tn.Turns.homes(Con{t, Con{u, ts}}); +ok = Gd.good.of(t, Con{u, ts}, deep, ed, r); Mb.spot.none(deep, g, Lk.Linked.width(l), Lk.Linked.layout(l), Lk.Linked.layout(l), Lk.Linked.pages(l), h, w, c, Gd.g.deep(deep, l, Tn.Turn.runtime(t), g, ok), Sp.paged.right(deep, g, l, Gd.g.paged(deep, l, Tn.Turn.runtime(t), g, ok)), e)) : {Sa.Fun(Tn.Turns.homes(Con{t, Con{u, ts}}), h, w) == None{} : E.One()}}; (+l2 = t1; +g2 = t2; +ok2 = Gd.good.of(u, ts, deep, ed, q); Mb.none.spot(deep, g2, Lk.Linked.width(l2), Lk.Linked.layout(l2), Lk.Linked.layout(l2), Lk.Linked.pages(l2), h, w, c, Gd.g.deep(deep, l2, t6, g2, ok2), Sp.paged.right(deep, g2, l2, Gd.g.paged(deep, l2, t6, g2, ok2)), {\{None: \{Tuple: _ => \{Tuple: _ => a => (%a : {E.Of(_, h, w) == None{} : E.One()}; %G.edits.get(t3, t2, h, t4) : {E.Of(_, h, w) == None{} : E.One()}; t7); \{}}; \{}}; \{Some: \{Lk.Edit: _ => +o2 => +p => \{Tuple: _ => \{Tuple: c1 => \{Tuple: a => b => (%Equal.sym(G.Obj(), G.Get(t2, h), o2, b) : {E.Of(_, h, w) == None{} : E.One()}; By.bool(Nat.is_lt(w, Lk.Maybe.count(p)), b2 => @e2: K.No(b2) -> @h2: {E.Late(b2, E.Of(o2, h, w)) == None{} : E.One()} -> {E.Of(o2, h, w) == None{} : E.One()}, e2 => h2 => K.ft({E.Of(o2, h, w) == None{} : E.One()}, e2), e2 => h2 => h2)({\{None: e3 => A1.lt.none(w); \{Some: +q2 => e3 => (%E.count.len(q2) : K.No(Nat.is_lt(w, _)); get.past(Ob.Body, Lk.Obj.bodies(q2), w, Pa.its.none(Te.get.of2(q2, w), h, w, e3))); \{}}} : @p2: G.Obj() -> @e3: {E.Of(p2, h, w) == None{} : E.One()} -> K.No(Nat.is_lt(w, Lk.Maybe.count(p2)))}(p, (%a : {E.Of(_, h, w) == None{} : E.One()}; %G.edits.get(t3, t2, h, t4) : {E.Of(_, h, w) == None{} : E.One()}; t7)))((%c1 : {_ == None{} : E.One()}; nc))); \{}}; \{}}; \{}}; \{}}; \{}}} : @m2: E.Edit() -> @s3: E.Says(t3, t2, h, w, c, m2) -> {Sa.Fun(t2, h, w) == None{} : E.One()}}(E.Edited(t3, h), E.says(t3, t2, h, w, c, Th.right.fair(t, Con{u, ts}, r))))))) : {Nb.Num.fn(l, h, w) == _ : U32}
  num.at(deep, ed, t, Con{u, ts}, r, h, d, w, low, c)
