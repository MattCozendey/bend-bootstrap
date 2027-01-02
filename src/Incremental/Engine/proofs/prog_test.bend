# The engine: a program that passes the test is the program
# =======================================================
#
# The edits of a compile are those of the homes that it looked at. They make the new table out
# of the last program (reg). So what prog_held.bend says of each home of the new table, it says
# of each home of the program: this is the law a_tested_program.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Wasm/Object/impl.bend as Ob
import ../../../Compiler/Wasm/Link/impl.bend as Lk
import ../../../Compiler/Wasm/Link/numbers.bend as Nb
import ../../../Compiler/Wasm/Link/proofs/num_order.bend as O
import ../../../Compiler/Wasm/Link/proofs/num_sorted.bend as S
import ../../../Compiler/Wasm/Link/proofs/num_reg.bend as G
import ../../../Compiler/Wasm/Link/proofs/num_edit.bend as E
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as En
import ./ops.bend as Op
import ./turns.bend as Tn
import ./laws.bend as La
import ./prog_one.bend as Po
import ./prog_names.bend as Pn
import ./prog_looked.bend as Pl
import ./prog_held.bend as H
import ../../../Compiler/Wasm/Build/impl.bend as Bui
import ../../../Shared/proofs/split.bend as By

def T(b: Bool) -> Data:
  {b == True{} : Bool}

def F(b: Bool) -> Data:
  {b == False{} : Bool}

def Edits() -> Data:
  List<&2, Lk.Edit>

# One edit
# --------

# whether a home gets an edit: it changed, or its def has a mark
def Edits.has(mark: Bool, o: G.Obj(), p: G.Obj()) -> Bool:
  match mark o p:
    case False{} Some{_} Some{_}:
      mark
    case _ None{} None{}:
      False{}
    case _ _ _:
      True{}

def one.edited(b: Bool, o: G.Obj(), p: G.Obj(), +h: Nt.Home, +r: Edits(), +i: Nt.Home) -> {E.Edited(En.Edits.if(b, h, o, p, r), i) == E.Edited.if(Bool.and(Edits.has(b, o, p), En.Home.is_eq(i, h)), Lk.Edit{h, o, p}, E.Edited(r, i)) : E.Edit()}:
  match b o p:
    case False{} Some{_} Some{_}:
      {==}
    case False{} Some{_} None{}:
      {==}
    case False{} None{} Some{_}:
      {==}
    case False{} None{} None{}:
      {==}
    case True{} Some{_} Some{_}:
      {==}
    case True{} Some{_} None{}:
      {==}
    case True{} None{} Some{_}:
      {==}
    case True{} None{} None{}:
      {==}

# whether the home i has an edit when it was looked at
def Has(+c: H.Cx, +i: Nt.Home) -> Bool:
  Edits.has(En.Picked.has(H.Marks(c), En.Home.name(i)), Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Was(c))), Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Hs(c))))

def rt.none(+c: H.Cx) -> F(Has(c, Nt.Home.rt{})):
  By.bool(En.Picked.has(H.Marks(c), En.Home.name(Nt.Home.rt{})), b => F(Edits.has(b, None{}, None{})), {==}, {==})

# The edit of each home
# ---------------------

def if.same(a: Bool, b: Bool, -e: Lk.Edit, -r: E.Edit()) -> {E.Edited.if(Bool.and(a, b), e, E.Edited.if(Bool.and(b, True{}), e, r)) == E.Edited.if(b, e, r) : E.Edit()}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

# FACT: a home that was looked at has its edit, or none when it did not change
def edited(us: List<&2, Nt.Home>, +c: H.Cx, +r: Edits(), +i: Nt.Home) -> {E.Edited(En.Edits.of(us, H.Was(c), H.Hs(c), H.Marks(c), r), i) == E.Edited.if(Bool.and(En.Homes.are_in(us, i), Has(c, i)), Lk.Edit{i, Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Was(c))), Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Hs(c)))}, E.Edited(r, i)) : E.Edit()}:
  match us:
    case Nil{}:
      {==}
    case Con{+h, +rest}:
      +r1 = En.Edits.if(En.Picked.has(H.Marks(c), En.Home.name(h)), h, Bui.Seen.obj(Lk.Homes.get(Bui.Seen, h, H.Was(c))), Bui.Seen.obj(Lk.Homes.get(Bui.Seen, h, H.Hs(c))), r)
      Equal.trans(E.Edit(), E.Edited(En.Edits.of(rest, H.Was(c), H.Hs(c), H.Marks(c), r1), i), E.Edited.if(Bool.and(En.Homes.are_in(rest, i), Has(c, i)), Lk.Edit{i, Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Was(c))), Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Hs(c)))}, E.Edited(r1, i)), E.Edited.if(Bool.and(Bool.or(En.Home.is_eq(h, i), En.Homes.are_in(rest, i)), Has(c, i)), Lk.Edit{i, Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Was(c))), Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Hs(c)))}, E.Edited(r, i)),
        edited(rest, c, r1, i),
        (%Equal.sym(E.Edit(), E.Edited(r1, i), E.Edited.if(Bool.and(Has(c, h), En.Home.is_eq(i, h)), Lk.Edit{h, Bui.Seen.obj(Lk.Homes.get(Bui.Seen, h, H.Was(c))), Bui.Seen.obj(Lk.Homes.get(Bui.Seen, h, H.Hs(c)))}, E.Edited(r, i)), one.edited(En.Picked.has(H.Marks(c), En.Home.name(h)), Bui.Seen.obj(Lk.Homes.get(Bui.Seen, h, H.Was(c))), Bui.Seen.obj(Lk.Homes.get(Bui.Seen, h, H.Hs(c))), h, r, i)) :
          {E.Edited.if(Bool.and(En.Homes.are_in(rest, i), Has(c, i)), Lk.Edit{i, Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Was(c))), Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Hs(c)))}, _) == E.Edited.if(Bool.and(Bool.or(En.Home.is_eq(h, i), En.Homes.are_in(rest, i)), Has(c, i)), Lk.Edit{i, Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Was(c))), Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Hs(c)))}, E.Edited(r, i)) : E.Edit()};
         By.bool.of(En.Home.is_eq(h, i), b => {E.Edited.if(Bool.and(En.Homes.are_in(rest, i), Has(c, i)), Lk.Edit{i, Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Was(c))), Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Hs(c)))}, E.Edited.if(Bool.and(Has(c, h), En.Home.is_eq(i, h)), Lk.Edit{h, Bui.Seen.obj(Lk.Homes.get(Bui.Seen, h, H.Was(c))), Bui.Seen.obj(Lk.Homes.get(Bui.Seen, h, H.Hs(c)))}, E.Edited(r, i))) == E.Edited.if(Bool.and(Bool.or(b, En.Homes.are_in(rest, i)), Has(c, i)), Lk.Edit{i, Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Was(c))), Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Hs(c)))}, E.Edited(r, i)) : E.Edit()}, +eb => (%Equal.sym(Nt.Home, h, i, Po.home.eq(h, i, eb)) : {E.Edited.if(Bool.and(En.Homes.are_in(rest, i), Has(c, i)), Lk.Edit{i, Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Was(c))), Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Hs(c)))}, E.Edited.if(Bool.and(Has(c, _), En.Home.is_eq(i, _)), Lk.Edit{_, Bui.Seen.obj(Lk.Homes.get(Bui.Seen, _, H.Was(c))), Bui.Seen.obj(Lk.Homes.get(Bui.Seen, _, H.Hs(c)))}, E.Edited(r, i))) == E.Edited.if(Has(c, i), Lk.Edit{i, Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Was(c))), Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Hs(c)))}, E.Edited(r, i)) : E.Edit()}; %Equal.sym(Bool, En.Home.is_eq(i, i), True{}, Po.home.same(i)) : {E.Edited.if(Bool.and(En.Homes.are_in(rest, i), Has(c, i)), Lk.Edit{i, Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Was(c))), Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Hs(c)))}, E.Edited.if(Bool.and(Has(c, i), _), Lk.Edit{i, Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Was(c))), Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Hs(c)))}, E.Edited(r, i))) == E.Edited.if(Has(c, i), Lk.Edit{i, Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Was(c))), Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Hs(c)))}, E.Edited(r, i)) : E.Edit()}; if.same(En.Homes.are_in(rest, i), Has(c, i), Lk.Edit{i, Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Was(c))), Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Hs(c)))}, E.Edited(r, i))), +eb => (%Equal.sym(Bool, En.Home.is_eq(i, h), False{}, Pl.home.ne(h, i, eb)) : {E.Edited.if(Bool.and(En.Homes.are_in(rest, i), Has(c, i)), Lk.Edit{i, Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Was(c))), Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Hs(c)))}, E.Edited.if(Bool.and(Has(c, h), _), Lk.Edit{h, Bui.Seen.obj(Lk.Homes.get(Bui.Seen, h, H.Was(c))), Bui.Seen.obj(Lk.Homes.get(Bui.Seen, h, H.Hs(c)))}, E.Edited(r, i))) == E.Edited.if(Bool.and(En.Homes.are_in(rest, i), Has(c, i)), Lk.Edit{i, Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Was(c))), Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Hs(c)))}, E.Edited(r, i)) : E.Edit()}; Equal.cong(E.Edit(), E.Edit(), x => E.Edited.if(Bool.and(En.Homes.are_in(rest, i), Has(c, i)), Lk.Edit{i, Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Was(c))), Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Hs(c)))}, x), E.Edited.if(Bool.and(Has(c, h), False{}), Lk.Edit{h, Bui.Seen.obj(Lk.Homes.get(Bui.Seen, h, H.Was(c))), Bui.Seen.obj(Lk.Homes.get(Bui.Seen, h, H.Hs(c)))}, E.Edited(r, i)), E.Edited(r, i), By.bool(Has(c, h), x2 => {E.Edited.if(Bool.and(x2, False{}), Lk.Edit{h, Bui.Seen.obj(Lk.Homes.get(Bui.Seen, h, H.Was(c))), Bui.Seen.obj(Lk.Homes.get(Bui.Seen, h, H.Hs(c)))}, E.Edited(r, i)) == E.Edited(r, i) : E.Edit()}, {==}, {==}))))))

# Fair edits
# ----------

# no home of us has an edit in r
def Quiet(us: List<&2, Nt.Home>, +r: Edits()) -> Data:
  match us:
    case Nil{}:
      Unit
    case Con{+h, rest}:
      K.P2({E.Edited(r, h) == None{} : E.Edit()}, Quiet(rest, r))

def quiet.none(us: List<&2, Nt.Home>) -> Quiet(us, Nil{}):
  match us:
    case Nil{}:
      Unit{}
    case Con{_, +rest}:
      ({==}, quiet.none(rest))

def and.none(a: Bool, b: Bool, -e: Lk.Edit, -r: E.Edit(), n: (T(a) -> T(b) -> Empty), q: {r == None{} : E.Edit()}) -> {E.Edited.if(Bool.and(a, b), e, r) == None{} : E.Edit()}:
  match a b:
    case True{} True{}:
      Empty.absurd({E.Edited.if(a, e, r) == None{} : E.Edit()}, n({==})({==}))
    case True{} False{}:
      q
    case False{} True{}:
      q
    case False{} False{}:
      q

# the homes js of the list us, after the edit of the home h, which is not in it again
def quiet.more(js: List<&2, Nt.Home>, +us: List<&2, Nt.Home>, +c: H.Cx, +h: Nt.Home, +r: Edits(), +once: F(Bool.and(E.Def.is(h), En.Homes.are_in(us, h))), s: H.Sub(js, us), q: Quiet(js, r)) -> Quiet(js, En.Edits.if(En.Picked.has(H.Marks(c), En.Home.name(h)), h, Bui.Seen.obj(Lk.Homes.get(Bui.Seen, h, H.Was(c))), Bui.Seen.obj(Lk.Homes.get(Bui.Seen, h, H.Hs(c))), r)):
  match js:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      (a, b) = s
      (x, y) = q
      ((%Equal.sym(E.Edit(), E.Edited(En.Edits.if(En.Picked.has(H.Marks(c), En.Home.name(h)), h, Bui.Seen.obj(Lk.Homes.get(Bui.Seen, h, H.Was(c))), Bui.Seen.obj(Lk.Homes.get(Bui.Seen, h, H.Hs(c))), r), j), E.Edited.if(Bool.and(Has(c, h), En.Home.is_eq(j, h)), Lk.Edit{h, Bui.Seen.obj(Lk.Homes.get(Bui.Seen, h, H.Was(c))), Bui.Seen.obj(Lk.Homes.get(Bui.Seen, h, H.Hs(c)))}, E.Edited(r, j)), one.edited(En.Picked.has(H.Marks(c), En.Home.name(h)), Bui.Seen.obj(Lk.Homes.get(Bui.Seen, h, H.Was(c))), Bui.Seen.obj(Lk.Homes.get(Bui.Seen, h, H.Hs(c))), h, r, j)) : {_ == None{} : E.Edit()};
        and.none(Has(c, h), En.Home.is_eq(j, h), Lk.Edit{h, Bui.Seen.obj(Lk.Homes.get(Bui.Seen, h, H.Was(c))), Bui.Seen.obj(Lk.Homes.get(Bui.Seen, h, H.Hs(c)))}, E.Edited(r, j), u => v => {\{Nt.Home.def: +s2 => +k => once2 => has2 => in2 => Pl.not.both(En.Homes.are_in(us, Nt.Home.def{s2, k}), in2, once2, Empty); \{Nt.Home.rt: once2 => has2 => in2 => Pl.not.both(Has(c, Nt.Home.rt{}), has2, rt.none(c), Empty); \{}}} : @h2: Nt.Home -> @once2: F(Bool.and(E.Def.is(h2), En.Homes.are_in(us, h2))) -> @has2: T(Has(c, h2)) -> @in2: T(En.Homes.are_in(us, h2)) -> Empty}(h, once, u, (%Po.home.eq(j, h, v) : T(En.Homes.are_in(us, _)); a)), x)), quiet.more(rest, us, c, h, r, once, b, y))

def fair.of(us: List<&2, Nt.Home>, +c: H.Cx, +g: H.Given(c), +r: Edits(), once: Pl.Once(us), q: Quiet(us, r), +f: E.Fair(r, H.Reg(c))) -> E.Fair(En.Edits.of(us, H.Was(c), H.Hs(c), H.Marks(c), r), H.Reg(c)):
  match us:
    case Nil{}:
      f
    case Con{+h, +rest}:
      (+o1, o2) = once
      (q1, q2) = q
      fair.of(rest, c, g, En.Edits.if(En.Picked.has(H.Marks(c), En.Home.name(h)), h, Bui.Seen.obj(Lk.Homes.get(Bui.Seen, h, H.Was(c))), Bui.Seen.obj(Lk.Homes.get(Bui.Seen, h, H.Hs(c))), r), o2, quiet.more(rest, rest, c, h, r, o1, H.sub.refl(rest), q2),
        {\{False: \{Some: _ => \{Some: _ => d2 => e2 => f; \{None: d2 => e2 => (d2({==}), (e2, (q1, f))); \{}}}; \{None: \{Some: _ => d2 => e2 => (d2({==}), (e2, (q1, f))); \{None: d2 => e2 => f; \{}}}; \{}}}; \{True: \{Some: _ => \{Some: _ => d2 => e2 => (d2({==}), (e2, (q1, f))); \{None: d2 => e2 => (d2({==}), (e2, (q1, f))); \{}}}; \{None: \{Some: _ => d2 => e2 => (d2({==}), (e2, (q1, f))); \{None: d2 => e2 => f; \{}}}; \{}}}; \{}}} : @b2: Bool -> @o3: G.Obj() -> @p2: G.Obj() -> @d2: ((T(Edits.has(b2, o3, p2)) -> T(E.Def.is(h)))) -> @e2: {G.Get(H.Reg(c), h) == o3 : G.Obj()} -> E.Fair(En.Edits.if(b2, h, o3, p2, r), H.Reg(c))}(En.Picked.has(H.Marks(c), En.Home.name(h)), Bui.Seen.obj(Lk.Homes.get(Bui.Seen, h, H.Was(c))), Bui.Seen.obj(Lk.Homes.get(Bui.Seen, h, H.Hs(c))), x => {\{Nt.Home.def: _ => _ => e3 => {==}; \{Nt.Home.rt: e3 => Pl.not.both(Has(c, Nt.Home.rt{}), e3, rt.none(c), T(False{})); \{}}} : @h2: Nt.Home -> @e3: T(Has(c, h2)) -> T(E.Def.is(h2))}(h, x), Equal.sym(G.Obj(), Bui.Seen.obj(Lk.Homes.get(Bui.Seen, h, H.Was(c))), G.Get(H.Reg(c), h), H.was(c, h, g))))

# the edits of the compile
def Es(+c: H.Cx) -> Edits():
  En.Edits.of(H.Us(c), H.Was(c), H.Hs(c), H.Marks(c), Nil{})

# FACT: each home that has an edit has one, with the object that it had
def fair(+c: H.Cx, +g: H.Given(c)) -> E.Fair(Es(c), H.Reg(c)):
  fair.of(H.Us(c), c, g, Nil{}, Pl.once.is(En.Names.homes(En.Picked.names(H.Marks(c)), H.Js(c)), Lk.Homes.none(Unit)), quiet.none(H.Us(c)), Unit{})

# The new program
# ---------------

def Prog(+c: H.Cx) -> G.Reg():
  G.Reg.edits(Es(c), H.Reg(c))

def turns.is(ts: Tn.Turns()) -> G.Is(Tn.Turns.homes(ts)):
  match ts:
    case Nil{}:
      Unit{}
    case Con{+t, +rest}:
      G.edits.is(Tn.Turn.edits(t), Tn.Turns.homes(rest), turns.is(rest))

def old.is(+c: H.Cx) -> G.Is(H.Reg(c)):
  turns.is(Con{H.One(c), H.Rest(c)})

def prog.is(+c: H.Cx) -> G.Is(Prog(c)):
  G.edits.is(Es(c), H.Reg(c), old.is(c))

# a home that has no edit is as it was
def same.if(b: Bool, o: G.Obj(), p: G.Obj(), e: F(Edits.has(b, o, p)), eq: (F(b) -> T(Maybe.is_some(&2, Ob.Obj, o)) -> T(Maybe.is_some(&2, Ob.Obj, p)) -> {o == p : G.Obj()})) -> {o == p : G.Obj()}:
  match b o p:
    case False{} Some{_} Some{_}:
      eq({==})({==})({==})
    case False{} Some{_} None{}:
      K.ft({o == p : G.Obj()}, e)
    case False{} None{} Some{_}:
      K.ft({o == p : G.Obj()}, e)
    case False{} None{} None{}:
      {==}
    case True{} Some{_} Some{_}:
      K.ft({o == p : G.Obj()}, e)
    case True{} Some{_} None{}:
      K.ft({o == p : G.Obj()}, e)
    case True{} None{} Some{_}:
      K.ft({o == p : G.Obj()}, e)
    case True{} None{} None{}:
      {==}

# without a mark the engine has the same object, before and now
def same.object(m: Maybe<&2, Bui.Seen>, l: Maybe<&2, Bui.Seen>, +c: H.Cx, +g: H.Given(c), +i: Nt.Home, +em: {Lk.Homes.get(Bui.Seen, i, H.Was(c)) == m : Maybe<&2, Bui.Seen>}, +el: {Lk.Homes.get(Bui.Seen, i, H.Hs(c)) == l : Maybe<&2, Bui.Seen>}, n: F(En.Picked.has(H.Marks(c), En.Home.name(i))), a: T(Maybe.is_some(&2, Ob.Obj, Bui.Seen.obj(m))), b: T(Maybe.is_some(&2, Ob.Obj, Bui.Seen.obj(l)))) -> {Bui.Seen.obj(m) == Bui.Seen.obj(l) : G.Obj()}:
  match m l:
    case Some{Bui.Seen{+o, +r, +p}} Some{Bui.Seen{+q, +r2, +p2}}:
      +x = {H.object.asks(H.Asks(c), H.Seed(c), H.Ops(c), i, o, H.quiet.object(i, o, H.Last(c), H.Old(c), H.stays.quiet(i, o, H.Last(c), H.Old(c), n, H.was.stays(c, i, g, Bui.Seen{o, r, p}, o, em, {==})))) : {En.Engine.object(i, H.New(c)) == Some{o} : G.Obj()}}
      Equal.trans(G.Obj(), Some{o}, En.Engine.object(i, H.New(c)), Some{q}, Equal.sym(G.Obj(), En.Engine.object(i, H.New(c)), Some{o}, x), H.object(c, i, g, Bui.Seen{q, r2, p2}, q, el, {==}))
    case Some{Bui.Seen{+o, _, _}} None{}:
      K.ff({Some{o} == l : G.Obj()}, b)
    case None{} +l0:
      K.ff({m == Bui.Seen.obj(l0) : G.Obj()}, a)

def same(b: Bool, +c: H.Cx, +g: H.Given(c), +i: Nt.Home, eb: {En.Homes.are_in(H.Us(c), i) == b : Bool}, n: F(Bool.and(b, Has(c, i)))) -> {Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Was(c))) == Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Hs(c))) : G.Obj()}:
  match b:
    case True{}:
      same.if(En.Picked.has(H.Marks(c), En.Home.name(i)), Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Was(c))), Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Hs(c))), n, x => y => z => same.object(Lk.Homes.get(Bui.Seen, i, H.Was(c)), Lk.Homes.get(Bui.Seen, i, H.Hs(c)), c, g, i, {==}, {==}, x, y, z))
    case False{}:
      match i:
        case Nt.Home.rt{}:
          {==}
        case Nt.Home.def{+s, +k}:
          +j = {i : Nt.Home}
          Equal.cong(Maybe<&2, Bui.Seen>, G.Obj(), m => Bui.Seen.obj(m), Lk.Homes.get(Bui.Seen, j, H.Was(c)), Lk.Homes.get(Bui.Seen, j, H.Hs(c)), Equal.sym(Maybe<&2, Bui.Seen>, Lk.Homes.get(Bui.Seen, j, H.Hs(c)), Lk.Homes.get(Bui.Seen, j, H.Was(c)), H.new.out(c, j, {==}, eb)))

# FACT: the new program has the objects of the new table
def reg(+c: H.Cx, +g: H.Given(c), +i: Nt.Home) -> {G.Get(Prog(c), i) == Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Hs(c))) : G.Obj()}:
  Equal.trans(G.Obj(), G.Get(Prog(c), i), G.After(Es(c), i, G.Get(H.Reg(c), i)), Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Hs(c))), G.edits.get(Es(c), H.Reg(c), i, old.is(c)),
    {\{True: eb2 => \{Tuple: _ => \{Tuple: _ => \{Tuple: a => _ => a; \{}}; \{}}; \{}}; \{False: eb2 => \{Tuple: _ => \{Tuple: _ => a => Equal.trans(G.Obj(), G.After(Es(c), i, G.Get(H.Reg(c), i)), G.Get(H.Reg(c), i), Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Hs(c))), a, Equal.trans(G.Obj(), G.Get(H.Reg(c), i), Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Was(c))), Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Hs(c))), Equal.sym(G.Obj(), Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Was(c))), G.Get(H.Reg(c), i), H.was(c, i, g)), same(En.Homes.are_in(H.Us(c), i), c, g, i, {==}, eb2))); \{}}; \{}}; \{}}} : @b2: Bool -> @eb2: {Bool.and(En.Homes.are_in(H.Us(c), i), Has(c, i)) == b2 : Bool} -> @s2: E.Says(Es(c), H.Reg(c), i, 0n, Ob.Body.filler(), E.Edited.if(b2, Lk.Edit{i, Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Was(c))), Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Hs(c)))}, None{})) -> {G.After(Es(c), i, G.Get(H.Reg(c), i)) == Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Hs(c))) : G.Obj()}}(Bool.and(En.Homes.are_in(H.Us(c), i), Has(c, i)), {==}, (%edited(H.Us(c), c, Nil{}, i) : E.Says(Es(c), H.Reg(c), i, 0n, Ob.Body.filler(), _); E.says(Es(c), H.Reg(c), i, 0n, Ob.Body.filler(), fair(c, g)))))

# One home of it
# --------------

def One(+c: H.Cx, +i: Nt.Home, +o: Ob.Obj) -> Data:
  K.P2({H.Obj(c, i) == Some{o} : G.Obj()}, K.P2({Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Hs(c))) == Some{o} : G.Obj()}, K.P2(T(En.Seen.is_held(Lk.Homes.get(Bui.Seen, i, H.Hs(c)), i, H.Hs(c), H.Ss(c))), K.P2(T(En.Homes.are_there(Ob.Obj.homes(o, Nil{}), H.Hs(c), En.Engine.defs(H.New(c)))), {En.Engine.object(i, H.New(c)) == Some{o} : G.Obj()}))))

def Found(m: Maybe<&2, Bui.Seen>, +o: Ob.Obj) -> Data:
  Sigma<&2, &2, Nat, r => Sigma<&2, &2, Maybe<&2, Nt.Home>, p => {m == Some{Bui.Seen{o, r, p}} : Maybe<&2, Bui.Seen>}>>

def one(+c: H.Cx, +g: H.Given(c), +i: Nt.Home, +o: Ob.Obj, e: {G.Get(Prog(c), i) == Some{o} : G.Obj()}) -> One(c, i, o):
  +s = {Equal.trans(G.Obj(), Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Hs(c))), G.Get(Prog(c), i), Some{o}, Equal.sym(G.Obj(), G.Get(Prog(c), i), Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Hs(c))), reg(c, g, i)), e) : {Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Hs(c))) == Some{o} : G.Obj()}}
  {\{Tuple: +r2 => \{Tuple: +p2 => +q2 => (+ob = {H.object(c, i, g, Bui.Seen{o, r2, p2}, o, q2, {==}) : {En.Engine.object(i, H.New(c)) == Some{o} : G.Obj()}}; (H.compiled(c, i, g, o, ob), (s, (H.held(c, i, g, o, r2, p2, q2), (H.there(c, i, g, o, r2, p2, q2), ob))))); \{}}; \{}} : @f2: Found(Lk.Homes.get(Bui.Seen, i, H.Hs(c)), o) -> One(c, i, o)}({\{Some: \{Bui.Seen: +q => +r => +p => e2 => (r, (p, Equal.cong(Ob.Obj, Maybe<&2, Bui.Seen>, x => Some{Bui.Seen{x, r, p}}, q, o, K.some.inj(Ob.Obj, q, o, e2)))); \{}}; \{None: e2 => K.none.some(Ob.Obj, Found(None{}, o), o, e2); \{}}} : @m2: Maybe<&2, Bui.Seen> -> @e2: {Bui.Seen.obj(m2) == Some{o} : G.Obj()} -> Found(m2, o)}(Lk.Homes.get(Bui.Seen, i, H.Hs(c)), s))

def one.seen(-c: H.Cx, -i: Nt.Home, -o: Ob.Obj, x: One(c, i, o)) -> {Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Hs(c))) == Some{o} : G.Obj()}:
  (_, (a, _)) = x
  a

def one.held(-c: H.Cx, -i: Nt.Home, -o: Ob.Obj, x: One(c, i, o)) -> T(En.Seen.is_held(Lk.Homes.get(Bui.Seen, i, H.Hs(c)), i, H.Hs(c), H.Ss(c))):
  (_, (_, (a, _))) = x
  a

def one.there(-c: H.Cx, -i: Nt.Home, -o: Ob.Obj, x: One(c, i, o)) -> T(En.Homes.are_there(Ob.Obj.homes(o, Nil{}), H.Hs(c), En.Engine.defs(H.New(c)))):
  (_, (_, (_, (a, _)))) = x
  a

def prog.has(+c: H.Cx, +g: H.Given(c), +j: Nt.Home, e: T(Bui.Homes.has(Bui.Seen, j, H.Hs(c)))) -> T(Po.Prog(Prog(c), j)):
  %Equal.sym(G.Obj(), G.Get(Prog(c), j), Bui.Seen.obj(Lk.Homes.get(Bui.Seen, j, H.Hs(c))), reg(c, g, j)) : T(Maybe.is_some(&2, Ob.Obj, _))
  {\{Some: \{Bui.Seen: _ => _ => _ => e2 => {==}; \{}}; \{None: e2 => e2; \{}}} : @m2: Maybe<&2, Bui.Seen> -> @e2: T(Maybe.is_some(&2, Bui.Seen, m2)) -> T(Maybe.is_some(&2, Ob.Obj, Bui.Seen.obj(m2)))}(Lk.Homes.get(Bui.Seen, j, H.Hs(c)), e)

def there(js: List<&2, Nt.Home>, +c: H.Cx, +g: H.Given(c), +a: T(En.Homes.are_there(js, H.Hs(c), En.Engine.defs(H.New(c))))) -> La.There(js, Prog(c), Op.Seed.fuel(H.Seed(c)), H.Ds(c)):
  match js:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      +f = Pl.Fits(j, H.Hs(c), En.Engine.defs(H.New(c)))
      (By.bool.of(Po.Prog(Prog(c), j), b => La.Unless(b, {H.Obj(c, j) == None{} : G.Obj()}), +eb => Unit{}, +eb => Pn.or.case(Bui.Homes.has(Bui.Seen, j, H.Hs(c)), En.Home.is_free(j, En.Engine.defs(H.New(c))), {H.Obj(c, j) == None{} : G.Obj()}, K.and.l(f, En.Homes.are_there(rest, H.Hs(c), En.Engine.defs(H.New(c))), a), x => Pl.not.both(Po.Prog(Prog(c), j), prog.has(c, g, j, x), eb, {H.Obj(c, j) == None{} : G.Obj()}), x => H.free.none(c, j, g, x))), there(rest, c, g, K.and.r(f, En.Homes.are_there(rest, H.Hs(c), En.Engine.defs(H.New(c))), a)))

def only(t: Nm.Trie<Bui.Seen>, +s: Nt.Side, +hs: Lk.Homes<Bui.Seen>, +c: H.Cx, +g: H.Given(c), +e: {H.Hs(c) == hs : Lk.Homes<Bui.Seen>}) -> La.Only(t, s, hs, Prog(c)):
  match t:
    case Nm.Trie.empty{}:
      Unit{}
    case Nm.Trie.node{_, +k, _, +lo, +hi}:
      (By.bool.of(Bui.Homes.has(Bui.Seen, Nt.Home.def{s, k}, hs), b => La.Unless(Bool.not(b), T(Po.Prog(Prog(c), Nt.Home.def{s, k}))), eb => prog.has(c, g, Nt.Home.def{s, k}, (%Equal.sym(Lk.Homes<Bui.Seen>, H.Hs(c), hs, e) : T(Bui.Homes.has(Bui.Seen, Nt.Home.def{s, k}, _)); eb)), eb => Unit{}), (only(lo, s, hs, c, g, e), only(hi, s, hs, c, g, e)))

# All homes
# ---------

def alls(+c: H.Cx) -> S.All(Nb.Part, Prog(c), x => S.Has(~Nb.Part, ~G.cmp, Prog(c), x)):
  S.self.all(~Nb.Part, ~G.cmp, ~G.flip, ~G.trans, ~Po.part.refl, Prog(c), prog.is(c))

def reached(gs: G.Reg(), +c: H.Cx, +g: H.Given(c), h: S.All(Nb.Part, gs, x => S.Has(~Nb.Part, ~G.cmp, Prog(c), x))) -> La.Reached(gs, Prog(c), H.Hs(c), H.Ss(c), Op.Seed.fuel(H.Seed(c)), H.Ds(c)):
  match gs:
    case Nil{}:
      Unit{}
    case Con{Nb.Part{+i, +o}, +rest}:
      (a, b) = h
      +x = {one(c, g, i, o, Po.get.has(Prog(c), i, o, a)) : One(c, i, o)}
      ({\{Tuple: a2 => _ => a2; \{}} : @x2: One(c, i, o) -> {H.Obj(c, i) == Some{o} : G.Obj()}}(x), (one.seen(c, i, o, x), (one.held(c, i, o, x), (there(Ob.Obj.homes(o, Nil{}), c, g, one.there(c, i, o, x)), reached(rest, c, g, b)))))

def stay(gs: G.Reg(), +c: H.Cx, +g: H.Given(c), +l: Lk.Linked, +k: Nat, +os: List<&2, Nt.Home>, h: S.All(Nb.Part, gs, x => S.Has(~Nb.Part, ~G.cmp, Prog(c), x))) -> La.Stay(gs, En.Last{l, H.Hs(c), k, H.Ss(c), os, En.Picked.empty()}, H.New(c)):
  match gs:
    case Nil{}:
      Unit{}
    case Con{Nb.Part{+i, +o}, +rest}:
      (a, b) = h
      +x = {one(c, g, i, o, Po.get.has(Prog(c), i, o, a)) : One(c, i, o)}
      ((one.seen(c, i, o, x), (one.held(c, i, o, x), ({\{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => a2 => a2; \{}}; \{}}; \{}}; \{}} : @x2: One(c, i, o) -> {En.Engine.object(i, H.New(c)) == Some{o} : G.Obj()}}(x), one.there(c, i, o, x)))), stay(rest, c, g, l, k, os, b))

# a home stays in the list
def odd.keep(es: Edits(), +r: List<&2, Nt.Home>, +i: Nt.Home, +e: T(En.Homes.are_in(r, i))) -> T(En.Homes.are_in(En.Edits.odd(es, r), i)):
  match es:
    case Nil{}:
      e
    case Con{Lk.Edit{+h, _, Some{+o}}, +rest}:
      odd.keep(rest, En.Home.odd.if(Lk.Home.keeps(h, o), h, r), i, By.bool(Lk.Home.keeps(h, o), b => T(En.Homes.are_in(En.Home.odd.if(b, h, r), i)), e, Po.in.r(En.Home.is_eq(h, i), En.Homes.are_in(r, i), e)))
    case Con{Lk.Edit{_, _, None{}}, +rest}:
      odd.keep(rest, r, i, e)

def Edit.new(e: E.Edit()) -> G.Obj():
  match e:
    case Some{Lk.Edit{_, _, p}}:
      p
    case None{}:
      e

# a home with a new object is in the list when this names hidden functions of others
def odd.new(es: Edits(), +r: List<&2, Nt.Home>, +i: Nt.Home, -h: Nt.Home, -a: G.Obj(), +o: Ob.Obj, e: {E.Edited(es, i) == Some{Lk.Edit{h, a, Some{o}}} : E.Edit()}) -> T(Bool.or(Lk.Home.keeps(i, o), En.Homes.are_in(En.Edits.odd(es, r), i))):
  match es:
    case Nil{}:
      K.none.some(Lk.Edit, T(Bool.or(Lk.Home.keeps(i, o), En.Homes.are_in(En.Edits.odd(es, r), i))), Lk.Edit{h, a, Some{o}}, e)
    case Con{Lk.Edit{+j, +x, Some{+q}}, +rest}:
      By.bool.of(En.Home.is_eq(i, j), b => @e2: {E.Edited.if(b, Lk.Edit{j, x, Some{q}}, E.Edited(rest, i)) == Some{Lk.Edit{h, a, Some{o}}} : E.Edit()} -> T(Bool.or(Lk.Home.keeps(i, o), En.Homes.are_in(En.Edits.odd(rest, En.Home.odd.if(Lk.Home.keeps(j, q), j, r)), i))), eb => e2 => (%Po.home.eq(i, j, eb) : T(Bool.or(Lk.Home.keeps(i, o), En.Homes.are_in(En.Edits.odd(rest, En.Home.odd.if(Lk.Home.keeps(_, q), _, r)), i))); %Equal.sym(Ob.Obj, q, o, K.some.inj(Ob.Obj, q, o, Equal.cong(E.Edit(), G.Obj(), y2 => Edit.new(y2), Some{Lk.Edit{j, x, Some{q}}}, Some{Lk.Edit{h, a, Some{o}}}, e2))) : T(Bool.or(Lk.Home.keeps(i, o), En.Homes.are_in(En.Edits.odd(rest, En.Home.odd.if(Lk.Home.keeps(i, _), i, r)), i))); By.bool(Lk.Home.keeps(i, o), b2 => T(Bool.or(b2, En.Homes.are_in(En.Edits.odd(rest, En.Home.odd.if(b2, i, r)), i))), {==}, odd.keep(rest, Con{i, r}, i, Po.in.l(En.Home.is_eq(i, i), En.Homes.are_in(r, i), Po.home.same(i))))), eb => e2 => odd.new(rest, En.Home.odd.if(Lk.Home.keeps(j, q), j, r), i, h, a, o, e2))(e)
    case Con{Lk.Edit{+j, +x, None{}}, +rest}:
      By.bool(En.Home.is_eq(i, j), b3 => @e3: {E.Edited.if(b3, Lk.Edit{j, x, None{}}, E.Edited(rest, i)) == Some{Lk.Edit{h, a, Some{o}}} : E.Edit()} -> T(Bool.or(Lk.Home.keeps(i, o), En.Homes.are_in(En.Edits.odd(rest, r), i))), e3 => K.none.some(Ob.Obj, T(Bool.or(Lk.Home.keeps(i, o), En.Homes.are_in(En.Edits.odd(rest, r), i))), o, Equal.cong(E.Edit(), G.Obj(), y3 => Edit.new(y3), Some{Lk.Edit{j, x, None{}}}, Some{Lk.Edit{h, a, Some{o}}}, e3)), e3 => odd.new(rest, r, i, h, a, o, e3))(e)

def odd.at(gs: G.Reg(), +h: Nt.Home, +o: Ob.Obj, e: {G.Get(gs, h) == Some{o} : G.Obj()}, +os: List<&2, Nt.Home>, d: Tn.Odd(gs, os)) -> T(Bool.or(Lk.Home.keeps(h, o), En.Homes.are_in(os, h))):
  match gs:
    case Nil{}:
      K.none.some(Ob.Obj, T(Bool.or(Lk.Home.keeps(h, o), En.Homes.are_in(os, h))), o, e)
    case Con{Nb.Part{+i, +q}, +rest}:
      (a, b) = d
      By.cmp.of(Lk.Home.cmp(h, i), c => @e2: {G.Its(Lk.Sorted.find.if(Nb.Part, c, Nb.Part{i, q}, u => Lk.Sorted.find(~Nb.Part, ~G.cmp, rest, G.Key(h)))) == Some{o} : G.Obj()} -> T(Bool.or(Lk.Home.keeps(h, o), En.Homes.are_in(os, h))), ec => e2 => K.none.some(Ob.Obj, T(Bool.or(Lk.Home.keeps(h, o), En.Homes.are_in(os, h))), o, e2), ec => e2 => (%K.some.inj(Ob.Obj, q, o, e2) : T(Bool.or(Lk.Home.keeps(h, _), En.Homes.are_in(os, h))); %Equal.sym(Nt.Home, h, i, O.home.eq(h, i, ec)) : T(Bool.or(Lk.Home.keeps(_, q), En.Homes.are_in(os, _))); a), ec => e2 => odd.at(rest, h, o, e2, os, b))(e)

def odd(gs: G.Reg(), +c: H.Cx, +g: H.Given(c), h: S.All(Nb.Part, gs, x => S.Has(~Nb.Part, ~G.cmp, Prog(c), x))) -> Tn.Odd(gs, En.Edits.odd(Es(c), En.Last.odd(H.Last(c)))):
  match gs:
    case Nil{}:
      Unit{}
    case Con{Nb.Part{+i, +o}, +rest}:
      (+a, b) = h
      (By.bool.of(Bool.and(En.Homes.are_in(H.Us(c), i), Has(c, i)), b2 => @ed: {E.Edited(Es(c), i) == E.Edited.if(b2, Lk.Edit{i, Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Was(c))), Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Hs(c)))}, None{}) : E.Edit()} -> T(Bool.or(Lk.Home.keeps(i, o), En.Homes.are_in(En.Edits.odd(Es(c), En.Last.odd(H.Last(c))), i))), eb => ed => odd.new(Es(c), En.Last.odd(H.Last(c)), i, i, Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Was(c))), o, (%one.seen(c, i, o, one(c, g, i, o, Po.get.has(Prog(c), i, o, a))) : {E.Edited(Es(c), i) == Some{Lk.Edit{i, Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Was(c))), _}} : E.Edit()}; ed)), eb => ed => (+old = {Equal.trans(G.Obj(), G.Get(H.Reg(c), i), Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Was(c))), Some{o}, Equal.sym(G.Obj(), Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Was(c))), G.Get(H.Reg(c), i), H.was(c, i, g)), Equal.trans(G.Obj(), Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Was(c))), Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Hs(c))), Some{o}, same(En.Homes.are_in(H.Us(c), i), c, g, i, {==}, eb), one.seen(c, i, o, one(c, g, i, o, Po.get.has(Prog(c), i, o, a))))) : {G.Get(H.Reg(c), i) == Some{o} : G.Obj()}}; Pn.or.case(Lk.Home.keeps(i, o), En.Homes.are_in(En.Last.odd(H.Last(c)), i), T(Bool.or(Lk.Home.keeps(i, o), En.Homes.are_in(En.Edits.odd(Es(c), En.Last.odd(H.Last(c))), i))), odd.at(H.Reg(c), i, o, old, En.Last.odd(H.Last(c)), H.odd(c, g)), x2 => Po.in.l(Lk.Home.keeps(i, o), En.Homes.are_in(En.Edits.odd(Es(c), En.Last.odd(H.Last(c))), i), x2), x2 => Po.in.r(Lk.Home.keeps(i, o), En.Homes.are_in(En.Edits.odd(Es(c), En.Last.odd(H.Last(c))), i), odd.keep(Es(c), En.Last.odd(H.Last(c)), i, x2)))))(edited(H.Us(c), c, Nil{}, i)), odd(rest, c, g, b))

# The law
# -------

def tested(+c: H.Cx, +g: H.Given(c), +l: Lk.Linked, +k: Nat, +os: List<&2, Nt.Home>) -> K.P2(E.Fair(Es(c), H.Reg(c)), K.P2(La.Program(Prog(c), H.Hs(c), H.Ss(c), Op.Seed.fuel(H.Seed(c)), H.Ds(c)), K.P2(Tn.Odd(Prog(c), En.Edits.odd(Es(c), En.Last.odd(H.Last(c)))), La.Stay(Prog(c), En.Last{l, H.Hs(c), k, H.Ss(c), os, En.Picked.empty()}, H.New(c))))):
  (fair(c, g), ((prog.is(c), ({\{Lk.Homes: +cs => +vs => +ts => +e2 => (+all = {Lk.Homes{cs, vs, ts} : Lk.Homes<Bui.Seen>}; (only(cs, Nt.Side.call{}, all, c, g, e2), (only(vs, Nt.Side.value{}, all, c, g, e2), only(ts, Nt.Side.tree{}, all, c, g, e2)))); \{}} : @hs2: Lk.Homes<Bui.Seen> -> @+e2: {H.Hs(c) == hs2 : Lk.Homes<Bui.Seen>} -> La.Table(hs2, Prog(c))}(H.Hs(c), {==}), (there(H.Ss(c), c, g, H.starts.there(c, g)), reached(Prog(c), c, g, alls(c))))), (odd(Prog(c), c, g, alls(c)), stay(Prog(c), c, g, l, k, os, alls(c)))))

# the turns of the law are those of c. This stands alone: the kernel in Lean compares the programs
# of two turns as they are written, or goes through the linker
def turns.cx(+n: Op.Seed, +h: Op.Ops(), +ds: List<&2, Bk.Def>, +t: Tn.Turn, +ts: Tn.Turns(), +as: List<&2, Nt.Home>, +js: List<&2, Nt.Home>, +ps: Lk.Homes<Bui.Seen>, +ss: List<&2, Nt.Home>) ->
  {Con{t, ts} == Con{H.One(H.Cx{n, h, ds, t, ts, as, js, ps, ss}), H.Rest(H.Cx{n, h, ds, t, ts, as, js, ps, ss})} : Tn.Turns()}:
  {==}

# LAW: whatever the search proposes, it is the program when it passes the test
def La.a_tested_program(n, h, ds, same, t, ts, kept, as, js, ps, ss, fine, l, k, os):
  tested(H.Cx{n, h, ds, t, ts, as, js, ps, ss}, (same, ((%turns.cx(n, h, ds, t, ts, as, js, ps, ss) : La.Kept(n, h, _); kept), fine)), l, k, os)
