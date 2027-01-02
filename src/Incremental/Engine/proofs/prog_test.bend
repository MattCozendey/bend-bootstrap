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
import ../../../Shared/proofs/bools.bend as Bo



def obj.get(i: Nt.Home, c: H.Cx) -> Maybe<&2, Ob.Obj>:
  Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Hs(c)))

def Edit.obj(+i: Nt.Home, +c: H.Cx) -> Lk.Edit:
  Lk.Edit{i, Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Was(c))), Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Hs(c)))}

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
    case _ Some{_} None{}:
      {==}
    case _ None{} Some{_}:
      {==}
    case _ None{} None{}:
      {==}
    case True{} Some{_} Some{_}:
      {==}
# whether the home i has an edit when it was looked at
def Has(+c: H.Cx, +i: Nt.Home) -> Bool:
  Edits.has(En.Picked.has(H.Marks(c), En.Home.name(i)), H.obj.get(i, c), obj.get(i, c))

def rt.none(+c: H.Cx) -> K.No(Has(c, Nt.Home.rt{})):
  By.bool(En.Picked.has(H.Marks(c), En.Home.name(Nt.Home.rt{})), b => K.No(Edits.has(b, None{}, None{})), {==}, {==})

# The edit of each home
# ---------------------

def if.same(a: Bool, b: Bool, -e: Lk.Edit, -r: E.Edit()) -> {E.Edited.if(Bool.and(a, b), e, E.Edited.if(Bool.and(b, True{}), e, r)) == E.Edited.if(b, e, r) : E.Edit()}:
  match a b:
    case True{} True{}:
      {==}
    case _ False{}:
      {==}
    case False{} True{}:
      {==}
# FACT: a home that was looked at has its edit, or none when it did not change
def edited(us: List<&2, Nt.Home>, +c: H.Cx, +r: Edits(), +i: Nt.Home) -> {E.Edited(En.Edits.of(us, H.Was(c), H.Hs(c), H.Marks(c), r), i) == E.Edited.if(Bool.and(En.Homes.are_in(us, i), Has(c, i)), Edit.obj(i, c), E.Edited(r, i)) : E.Edit()}:
  match us:
    case Nil{}:
      {==}
    case Con{+h, +rest}:
      +t6 = En.Homes.are_in(rest, i)
      -t3 = Edit.obj(i, c)
      -t2 = E.Edited(r, i)
      -t5 = E.Edited.if(Bool.and(Has(c, h), En.Home.is_eq(i, h)), Edit.obj(h, c), t2)
      -t4 = E.Edited.if(Bool.and(Bool.or(En.Home.is_eq(h, i), t6), Has(c, i)), t3, t2)
      -t1 = Bool.and(t6, Has(c, i))
      +r1 = En.Edits.if(En.Picked.has(H.Marks(c), En.Home.name(h)), h, H.obj.get(h, c), obj.get(h, c), r)
      Equal.trans(E.Edit(), E.Edited(En.Edits.of(rest, H.Was(c), H.Hs(c), H.Marks(c), r1), i), E.Edited.if(t1, t3, E.Edited(r1, i)), t4,
        edited(rest, c, r1, i),
        (%Equal.sym(E.Edit(), E.Edited(r1, i), t5, one.edited(En.Picked.has(H.Marks(c), En.Home.name(h)), H.obj.get(h, c), obj.get(h, c), h, r, i)) :
          {E.Edited.if(t1, t3, _) == t4 : E.Edit()};
         By.bool.of(En.Home.is_eq(h, i), b => {E.Edited.if(t1, t3, t5) == E.Edited.if(Bool.and(Bool.or(b, t6), Has(c, i)), t3, t2) : E.Edit()}, +eb => (%Equal.sym(Nt.Home, h, i, Po.home.eq(h, i, eb)) : {E.Edited.if(t1, t3, E.Edited.if(Bool.and(Has(c, _), En.Home.is_eq(i, _)), Lk.Edit{_, Bui.Seen.obj(Lk.Homes.get(Bui.Seen, _, H.Was(c))), Bui.Seen.obj(Lk.Homes.get(Bui.Seen, _, H.Hs(c)))}, t2)) == E.Edited.if(Has(c, i), t3, t2) : E.Edit()}; %Equal.sym(Bool, En.Home.is_eq(i, i), True{}, Po.home.same(i)) : {E.Edited.if(t1, t3, E.Edited.if(Bool.and(Has(c, i), _), t3, t2)) == E.Edited.if(Has(c, i), t3, t2) : E.Edit()}; if.same(t6, Has(c, i), t3, t2)), eb => (%Equal.sym(Bool, En.Home.is_eq(i, h), False{}, Pl.home.ne(h, i, eb)) : {E.Edited.if(t1, t3, E.Edited.if(Bool.and(Has(c, h), _), Edit.obj(h, c), t2)) == E.Edited.if(t1, t3, t2) : E.Edit()}; Equal.cong(E.Edit(), E.Edit(), x => E.Edited.if(t1, t3, x), E.Edited.if(Bool.and(Has(c, h), False{}), Edit.obj(h, c), t2), t2, By.bool(Has(c, h), x2 => {E.Edited.if(Bool.and(x2, False{}), Edit.obj(h, c), t2) == t2 : E.Edit()}, {==}, {==}))))))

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

def and.none(a: Bool, b: Bool, -e: Lk.Edit, -r: E.Edit(), n: (K.Yes(a) -> K.Yes(b) -> Empty), q: {r == None{} : E.Edit()}) -> {E.Edited.if(Bool.and(a, b), e, r) == None{} : E.Edit()}:
  match a b:
    case True{} True{}:
      Empty.absurd({E.Edited.if(a, e, r) == None{} : E.Edit()}, n({==})({==}))
    case _ False{}:
      q
    case False{} True{}:
      q
# the homes js of the list us, after the edit of the home h, which is not in it again
def quiet.more(js: List<&2, Nt.Home>, +us: List<&2, Nt.Home>, +c: H.Cx, +h: Nt.Home, +r: Edits(), +once: K.No(Bool.and(E.Def.is(h), En.Homes.are_in(us, h))), s: H.Sub(js, us), q: Quiet(js, r)) -> Quiet(js, En.Edits.if(En.Picked.has(H.Marks(c), En.Home.name(h)), h, H.obj.get(h, c), obj.get(h, c), r)):
  match js:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      (a, b) = s
      (x, y) = q
      ((%Equal.sym(E.Edit(), E.Edited(En.Edits.if(En.Picked.has(H.Marks(c), En.Home.name(h)), h, H.obj.get(h, c), obj.get(h, c), r), j), E.Edited.if(Bool.and(Has(c, h), En.Home.is_eq(j, h)), Edit.obj(h, c), E.Edited(r, j)), one.edited(En.Picked.has(H.Marks(c), En.Home.name(h)), H.obj.get(h, c), obj.get(h, c), h, r, j)) : {_ == None{} : E.Edit()};
        and.none(Has(c, h), En.Home.is_eq(j, h), Edit.obj(h, c), E.Edited(r, j), u => v => {\{Nt.Home.def: s2 => k => once2 => has2 => in2 => Pl.not.both(En.Homes.are_in(us, Nt.Home.def{s2, k}), in2, once2, Empty); \{Nt.Home.rt: once2 => has2 => in2 => Pl.not.both(Has(c, Nt.Home.rt{}), has2, rt.none(c), Empty); \{}}} : @h2: Nt.Home -> @once2: K.No(Bool.and(E.Def.is(h2), En.Homes.are_in(us, h2))) -> @has2: K.Yes(Has(c, h2)) -> @in2: K.Yes(En.Homes.are_in(us, h2)) -> Empty}(h, once, u, (%Po.home.eq(j, h, v) : K.Yes(En.Homes.are_in(us, _)); a)), x)), quiet.more(rest, us, c, h, r, once, b, y))

def fair.of(us: List<&2, Nt.Home>, +c: H.Cx, +g: H.Given(c), +r: Edits(), once: Pl.Once(us), q: Quiet(us, r), +f: E.Fair(r, H.Reg(c))) -> E.Fair(En.Edits.of(us, H.Was(c), H.Hs(c), H.Marks(c), r), H.Reg(c)):
  match us:
    case Nil{}:
      f
    case Con{+h, +rest}:
      (+o1, o2) = once
      (q1, q2) = q
      fair.of(rest, c, g, En.Edits.if(En.Picked.has(H.Marks(c), En.Home.name(h)), h, H.obj.get(h, c), obj.get(h, c), r), o2, quiet.more(rest, rest, c, h, r, o1, H.sub.refl(rest), q2),
        {\{False: \{Some: _ => \{Some: _ => d2 => e2 => f; \{None: d2 => e2 => (d2({==}), (e2, (q1, f))); \{}}}; \{None: \{Some: _ => d2 => e2 => (d2({==}), (e2, (q1, f))); \{None: d2 => e2 => f; \{}}}; \{}}}; \{True: \{Some: _ => \{Some: _ => d2 => e2 => (d2({==}), (e2, (q1, f))); \{None: d2 => e2 => (d2({==}), (e2, (q1, f))); \{}}}; \{None: \{Some: _ => d2 => e2 => (d2({==}), (e2, (q1, f))); \{None: d2 => e2 => f; \{}}}; \{}}}; \{}}} : @b2: Bool -> @o3: G.Obj() -> @p2: G.Obj() -> @d2: ((K.Yes(Edits.has(b2, o3, p2)) -> K.Yes(E.Def.is(h)))) -> @e2: {G.Get(H.Reg(c), h) == o3 : G.Obj()} -> E.Fair(En.Edits.if(b2, h, o3, p2, r), H.Reg(c))}(En.Picked.has(H.Marks(c), En.Home.name(h)), H.obj.get(h, c), obj.get(h, c), x => {\{Nt.Home.def: _ => _ => e3 => {==}; \{Nt.Home.rt: e3 => Pl.not.both(Has(c, Nt.Home.rt{}), e3, rt.none(c), K.Yes(False{})); \{}}} : @h2: Nt.Home -> @e3: K.Yes(Has(c, h2)) -> K.Yes(E.Def.is(h2))}(h, x), Equal.sym(G.Obj(), H.obj.get(h, c), G.Get(H.Reg(c), h), H.was(c, h, g))))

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
def same.if(b: Bool, o: G.Obj(), p: G.Obj(), e: K.No(Edits.has(b, o, p)), eq: (K.No(b) -> K.Yes(Maybe.is_some(&2, Ob.Obj, o)) -> K.Yes(Maybe.is_some(&2, Ob.Obj, p)) -> {o == p : G.Obj()})) -> {o == p : G.Obj()}:
  match b o p:
    case False{} Some{_} Some{_}:
      eq({==})({==})({==})
    case _ Some{_} None{}:
      K.ft({o == p : G.Obj()}, e)
    case _ None{} Some{_}:
      K.ft({o == p : G.Obj()}, e)
    case _ None{} None{}:
      {==}
    case True{} Some{_} Some{_}:
      K.ft({o == p : G.Obj()}, e)
# without a mark the engine has the same object, before and now
def same.object(m: Maybe<&2, Bui.Seen>, l: Maybe<&2, Bui.Seen>, +c: H.Cx, +g: H.Given(c), +i: Nt.Home, +em: {H.get.Was(i, c) == m : Maybe<&2, Bui.Seen>}, +el: {H.get.Hs(i, c) == l : Maybe<&2, Bui.Seen>}, n: K.No(En.Picked.has(H.Marks(c), En.Home.name(i))), a: K.Yes(Maybe.is_some(&2, Ob.Obj, Bui.Seen.obj(m))), b: K.Yes(Maybe.is_some(&2, Ob.Obj, Bui.Seen.obj(l)))) -> {Bui.Seen.obj(m) == Bui.Seen.obj(l) : G.Obj()}:
  match m l:
    case Some{Bui.Seen{+o, +r, +p}} Some{Bui.Seen{+q, +r2, +p2}}:
      +x = {H.object.asks(H.Asks(c), H.Seed(c), H.Ops(c), i, o, H.quiet.object(i, o, H.Last(c), H.Old(c), H.stays.quiet(i, o, H.Last(c), H.Old(c), n, H.was.stays(c, i, g, Bui.Seen{o, r, p}, o, em, {==})))) : {En.Engine.object(i, H.New(c)) == Some{o} : G.Obj()}}
      %x : {_ == Some{q} : G.Obj()}
      H.object(c, i, g, Bui.Seen{q, r2, p2}, q, el, {==})
    case Some{Bui.Seen{+o, _, _}} None{}:
      K.ff({Some{o} == l : G.Obj()}, b)
    case None{} +l0:
      K.ff({m == Bui.Seen.obj(l0) : G.Obj()}, a)

def same(b: Bool, +c: H.Cx, +g: H.Given(c), +i: Nt.Home, eb: {En.Homes.are_in(H.Us(c), i) == b : Bool}, n: K.No(Bool.and(b, Has(c, i)))) -> {H.obj.get(i, c) == obj.get(i, c) : G.Obj()}:
  match b:
    case True{}:
      same.if(En.Picked.has(H.Marks(c), En.Home.name(i)), H.obj.get(i, c), obj.get(i, c), n, x => y => z => same.object(H.get.Was(i, c), H.get.Hs(i, c), c, g, i, {==}, {==}, x, y, z))
    case False{}:
      match i:
        case Nt.Home.rt{}:
          {==}
        case Nt.Home.def{+s, +k}:
          +j = {i : Nt.Home}
          %Equal.sym(Maybe<&2, Bui.Seen>, H.get.Hs(j, c), H.get.Was(j, c), H.new.out(c, j, {==}, eb)) : {H.obj.get(j, c) == Bui.Seen.obj(_) : G.Obj()}
          {==}

# FACT: the new program has the objects of the new table
def reg(+c: H.Cx, +g: H.Given(c), +i: Nt.Home) -> {G.Get(Prog(c), i) == obj.get(i, c) : G.Obj()}:
  +t2 = En.Homes.are_in(H.Us(c), i)
  -t1 = G.After(Es(c), i, G.Get(H.Reg(c), i))
  Equal.trans(G.Obj(), G.Get(Prog(c), i), t1, obj.get(i, c), G.edits.get(Es(c), H.Reg(c), i, old.is(c)),
    {\{True: eb2 => \{Tuple: _ => \{Tuple: _ => \{Tuple: a => _ => a; \{}}; \{}}; \{}}; \{False: eb2 => \{Tuple: _ => \{Tuple: _ => a => (%same(t2, c, g, i, {==}, eb2) : {t1 == _ : G.Obj()}; %Equal.sym(G.Obj(), H.obj.get(i, c), G.Get(H.Reg(c), i), H.was(c, i, g)) : {t1 == _ : G.Obj()}; a); \{}}; \{}}; \{}}} : @b2: Bool -> @eb2: {Bool.and(t2, Has(c, i)) == b2 : Bool} -> @s2: E.Says(Es(c), H.Reg(c), i, 0n, Ob.Body.filler(), E.Edited.if(b2, Edit.obj(i, c), None{})) -> {t1 == obj.get(i, c) : G.Obj()}}(Bool.and(t2, Has(c, i)), {==}, (%edited(H.Us(c), c, Nil{}, i) : E.Says(Es(c), H.Reg(c), i, 0n, Ob.Body.filler(), _); E.says(Es(c), H.Reg(c), i, 0n, Ob.Body.filler(), fair(c, g)))))

# One home of it
# --------------

def One(+c: H.Cx, +i: Nt.Home, +o: Ob.Obj) -> Data:
  K.P2({H.Obj(c, i) == Some{o} : G.Obj()}, K.P2({obj.get(i, c) == Some{o} : G.Obj()}, K.P2(K.Yes(En.Seen.is_held(H.get.Hs(i, c), i, H.Hs(c), H.Ss(c))), K.P2(K.Yes(En.Homes.are_there(Ob.Obj.homes(o, Nil{}), H.Hs(c), En.Engine.defs(H.New(c)))), {En.Engine.object(i, H.New(c)) == Some{o} : G.Obj()}))))

def Found(m: Maybe<&2, Bui.Seen>, +o: Ob.Obj) -> Data:
  Sigma<&2, &2, Nat, r => Sigma<&2, &2, Maybe<&2, Nt.Home>, p => {m == Some{Bui.Seen{o, r, p}} : Maybe<&2, Bui.Seen>}>>

def one(+c: H.Cx, +g: H.Given(c), +i: Nt.Home, +o: Ob.Obj, e: {G.Get(Prog(c), i) == Some{o} : G.Obj()}) -> One(c, i, o):
  +t9 = Ob.Obj.homes(o, Nil{})
  +t6 = H.get.Hs(i, c)
  +t5 = En.Last.start(H.Last(c))
  -t2 = En.Homes.are_there(t9, H.Hs(c), En.Engine.defs(H.New(c)))
  -t1 = K.Yes(En.Seen.is_held(t6, i, H.Hs(c), H.Ss(c)))
  +s = {Equal.trans(G.Obj(), obj.get(i, c), G.Get(Prog(c), i), Some{o}, Equal.sym(G.Obj(), G.Get(Prog(c), i), obj.get(i, c), reg(c, g, i)), e) : {obj.get(i, c) == Some{o} : G.Obj()}}
  {\{Tuple: +r2 => \{Tuple: +p2 => +q2 => (+t3: Bui.Seen = Bui.Seen{o, r2, p2}; +t7 = H.some.def(i, H.Hs(c), H.has.some(i, H.Hs(c), t3, q2)); +t4 = En.Seen.is_held(Some{t3}, i, H.Hs(c), H.Ss(c)); (+ob = {H.object(c, i, g, t3, o, q2, {==}) : {En.Engine.object(i, H.New(c)) == Some{o} : G.Obj()}}; (H.compiled(c, i, g, o, ob), (s, (By.bool.of(En.Homes.are_in(H.Us(c), i), b => t1, +eb => (+all = {(%q2 : K.Yes(En.Seen.is_fine(_, i, H.Hs(c), H.Ss(c), H.New(c))); H.tested(c, i, g, eb)) : K.Yes(Bool.and(t4, t2))}; %Equal.sym(Maybe<&2, Bui.Seen>, t6, Some{t3}, q2) : K.Yes(En.Seen.is_held(_, i, H.Hs(c), H.Ss(c))); K.and.l(t4, t2, all)), eb => (+ew = {Equal.trans(Maybe<&2, Bui.Seen>, H.get.Was(i, c), t6, Some{t3}, Equal.sym(Maybe<&2, Bui.Seen>, t6, H.get.Was(i, c), H.new.out(c, i, t7, eb)), q2) : {H.get.Was(i, c) == Some{t3} : Maybe<&2, Bui.Seen>}}; By.maybe(Nt.Home, p2, p22 => @+e2: {t6 == Some{Bui.Seen{o, r2, p22}} : Maybe<&2, Bui.Seen>} -> @a: K.Yes(En.Seen.is_held(Some{Bui.Seen{o, r2, p22}}, i, H.Was(c), t5)) -> t1, +e2 => a => Pl.held.at(t5, H.Hs(c), H.Ss(c), i, (+a2 = En.Homes.are_held(t5, H.Hs(c), H.Ss(c)); +b2 = En.Homes.are_there(H.Ss(c), H.Hs(c), En.Engine.defs(H.New(c))); K.and.l(a2, b2, K.and.l(Bool.and(a2, b2), En.Homes.are_fine(H.Us(c), H.Hs(c), H.Was(c), H.Ss(c), H.New(c)), H.given.fine(c, g)))), a), +h => e2 => a => (+t8 = H.get.Was(h, c); {\{None: em2 => a4 => K.ff(t1, a4); \{Some: \{Bui.Seen: +q => +r1 => +p1 => +em2 => +a4 => By.bool.of(En.Homes.are_in(H.Us(c), h), b3 => t1, eb2 => Pl.held.at(Ob.Obj.homes(q, Nil{}), H.Hs(c), H.Ss(c), i, (%em2 : K.Yes(En.Homes.are_held(En.Seen.homes(_), H.Hs(c), H.Ss(c))); K.and.r(En.Seen.is_fine(H.get.Hs(h, c), h, H.Hs(c), H.Ss(c), H.New(c)), En.Homes.are_held(En.Seen.homes(t8), H.Hs(c), H.Ss(c)), Pl.fine.at(H.Us(c), H.Hs(c), H.Was(c), H.Ss(c), H.New(c), h, H.looked.fine(c, g), eb2))), Po.names.in(q, i, K.and.r(Nat.is_lt(r1, r2), En.Obj.names(q, i), a4))), eb2 => (%Equal.sym(Maybe<&2, Bui.Seen>, t6, Some{Bui.Seen{o, r2, Some{h}}}, e2) : K.Yes(En.Seen.is_held(_, i, H.Hs(c), H.Ss(c))); %Equal.sym(Maybe<&2, Bui.Seen>, H.get.Hs(h, c), t8, H.new.out(c, h, H.some.def(h, H.Was(c), H.has.some(h, H.Was(c), Bui.Seen{q, r1, p1}, em2)), eb2)) : K.Yes(En.Seen.is_over(_, i, r2)); %Equal.sym(Maybe<&2, Bui.Seen>, t8, Some{Bui.Seen{q, r1, p1}}, em2) : K.Yes(En.Seen.is_over(_, i, r2)); a4)); \{}}; \{}}} : @m2: Maybe<&2, Bui.Seen> -> @+em2: {t8 == m2 : Maybe<&2, Bui.Seen>} -> @+a4: K.Yes(En.Seen.is_over(m2, i, r2)) -> t1}(t8, {==}, a)))(q2)((%ew : K.Yes(En.Seen.is_held(_, i, H.Was(c), t5)); {\{Tuple: _ => \{Tuple: a3 => _ => a3; \{}}; \{}} : @s2: La.Stays(i, o, H.Last(c), H.Old(c)) -> K.Yes(En.Seen.is_held(Lk.Homes.get(Bui.Seen, i, En.Last.homes(H.Last(c))), i, En.Last.homes(H.Last(c)), t5))}(H.was.stays(c, i, g, t3, o, ew, {==})))))), (By.bool.of(En.Homes.are_in(H.Us(c), i), b => K.Yes(t2), +eb => K.and.r(t4, t2, (%q2 : K.Yes(En.Seen.is_fine(_, i, H.Hs(c), H.Ss(c), H.New(c))); H.tested(c, i, g, eb))), eb => H.there.out(t9, c, i, g, o, r2, p2, q2, H.old.quiet(c, i, g, t7, eb, t3, o, q2, {==}), H.sub.refl(t9))), ob)))))); \{}}; \{}} : @f2: Found(t6, o) -> One(c, i, o)}({\{Some: \{Bui.Seen: +q => +r => +p => e2 => (r, (p, Equal.cong(Ob.Obj, Maybe<&2, Bui.Seen>, x => Some{Bui.Seen{x, r, p}}, q, o, K.some.inj(Ob.Obj, q, o, e2)))); \{}}; \{None: e2 => K.none.some(Ob.Obj, Found(None{}, o), o, e2); \{}}} : @m2: Maybe<&2, Bui.Seen> -> @e2: {Bui.Seen.obj(m2) == Some{o} : G.Obj()} -> Found(m2, o)}(t6, s))

def one.seen(-c: H.Cx, -i: Nt.Home, -o: Ob.Obj, x: One(c, i, o)) -> {obj.get(i, c) == Some{o} : G.Obj()}:
  (_, (a, _)) = x
  a

def one.held(-c: H.Cx, -i: Nt.Home, -o: Ob.Obj, x: One(c, i, o)) -> K.Yes(En.Seen.is_held(H.get.Hs(i, c), i, H.Hs(c), H.Ss(c))):
  (_, (_, (a, _))) = x
  a

def one.there(-c: H.Cx, -i: Nt.Home, -o: Ob.Obj, x: One(c, i, o)) -> K.Yes(En.Homes.are_there(Ob.Obj.homes(o, Nil{}), H.Hs(c), En.Engine.defs(H.New(c)))):
  (_, (_, (_, (a, _)))) = x
  a

def prog.has(+c: H.Cx, +g: H.Given(c), +j: Nt.Home, e: K.Yes(Bui.Homes.has(Bui.Seen, j, H.Hs(c)))) -> K.Yes(Po.Prog(Prog(c), j)):
  %Equal.sym(G.Obj(), G.Get(Prog(c), j), obj.get(j, c), reg(c, g, j)) : K.Yes(Maybe.is_some(&2, Ob.Obj, _))
  {\{Some: \{Bui.Seen: _ => _ => _ => e2 => {==}; \{}}; \{None: e2 => e2; \{}}} : @m2: Maybe<&2, Bui.Seen> -> @e2: K.Yes(Maybe.is_some(&2, Bui.Seen, m2)) -> K.Yes(Maybe.is_some(&2, Ob.Obj, Bui.Seen.obj(m2)))}(H.get.Hs(j, c), e)

def there(js: List<&2, Nt.Home>, +c: H.Cx, +g: H.Given(c), +a: K.Yes(En.Homes.are_there(js, H.Hs(c), En.Engine.defs(H.New(c))))) -> La.There(js, Prog(c), Op.Seed.fuel(H.Seed(c)), H.Ds(c)):
  match js:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      +t1 = En.Engine.defs(H.New(c))
      +f = Pl.Fits(j, H.Hs(c), t1)
      (By.bool.of(Po.Prog(Prog(c), j), b => La.Unless(b, {H.Obj(c, j) == None{} : G.Obj()}), +eb => Unit{}, eb => Pn.or.case(Bui.Homes.has(Bui.Seen, j, H.Hs(c)), En.Home.is_free(j, t1), {H.Obj(c, j) == None{} : G.Obj()}, K.and.l(f, En.Homes.are_there(rest, H.Hs(c), t1), a), x => Pl.not.both(Po.Prog(Prog(c), j), prog.has(c, g, j, x), eb, {H.Obj(c, j) == None{} : G.Obj()}), x => H.free.none(c, j, g, x))), there(rest, c, g, K.and.r(f, En.Homes.are_there(rest, H.Hs(c), t1), a)))

def only(t: Nm.Trie<Bui.Seen>, +s: Nt.Side, +hs: Lk.Homes<Bui.Seen>, +c: H.Cx, +g: H.Given(c), +e: {H.Hs(c) == hs : Lk.Homes<Bui.Seen>}) -> La.Only(t, s, hs, Prog(c)):
  match t:
    case Nm.Trie.empty{}:
      Unit{}
    case Nm.Trie.node{_, +k, _, +lo, +hi}:
      (By.bool.of(Bui.Homes.has(Bui.Seen, Nt.Home.def{s, k}, hs), b => La.Unless(Bool.not(b), K.Yes(Po.Prog(Prog(c), Nt.Home.def{s, k}))), eb => prog.has(c, g, Nt.Home.def{s, k}, (%Equal.sym(Lk.Homes<Bui.Seen>, H.Hs(c), hs, e) : K.Yes(Bui.Homes.has(Bui.Seen, Nt.Home.def{s, k}, _)); eb)), eb => Unit{}), (only(lo, s, hs, c, g, e), only(hi, s, hs, c, g, e)))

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
def odd.keep(es: Edits(), +r: List<&2, Nt.Home>, +i: Nt.Home, +e: K.Yes(En.Homes.are_in(r, i))) -> K.Yes(En.Homes.are_in(En.Edits.odd(es, r), i)):
  match es:
    case Nil{}:
      e
    case Con{Lk.Edit{+h, _, Some{+o}}, +rest}:
      odd.keep(rest, En.Home.odd.if(Lk.Home.keeps(h, o), h, r), i, By.bool(Lk.Home.keeps(h, o), b => K.Yes(En.Homes.are_in(En.Home.odd.if(b, h, r), i)), e, Bo.or.r(En.Home.is_eq(h, i), En.Homes.are_in(r, i), e)))
    case Con{Lk.Edit{_, _, None{}}, +rest}:
      odd.keep(rest, r, i, e)

def Edit.new(e: E.Edit()) -> G.Obj():
  match e:
    case Some{Lk.Edit{_, _, p}}:
      p
    case None{}:
      e

# a home with a new object is in the list when this names hidden functions of others
def odd.new(es: Edits(), +r: List<&2, Nt.Home>, +i: Nt.Home, -h: Nt.Home, -a: G.Obj(), +o: Ob.Obj, e: {E.Edited(es, i) == Some{Lk.Edit{h, a, Some{o}}} : E.Edit()}) -> K.Yes(Bool.or(Lk.Home.keeps(i, o), En.Homes.are_in(En.Edits.odd(es, r), i))):
  match es:
    case Nil{}:
      K.none.some(Lk.Edit, K.Yes(Bool.or(Lk.Home.keeps(i, o), En.Homes.are_in(En.Edits.odd(es, r), i))), Lk.Edit{h, a, Some{o}}, e)
    case Con{Lk.Edit{+j, +x, Some{+q}}, +rest}:
      +t1 = Lk.Home.keeps(i, o)
      By.bool.of(En.Home.is_eq(i, j), b => @e2: {E.Edited.if(b, Lk.Edit{j, x, Some{q}}, E.Edited(rest, i)) == Some{Lk.Edit{h, a, Some{o}}} : E.Edit()} -> K.Yes(Bool.or(t1, En.Homes.are_in(En.Edits.odd(rest, En.Home.odd.if(Lk.Home.keeps(j, q), j, r)), i))), eb => e2 => (%Po.home.eq(i, j, eb) : K.Yes(Bool.or(t1, En.Homes.are_in(En.Edits.odd(rest, En.Home.odd.if(Lk.Home.keeps(_, q), _, r)), i))); %Equal.sym(Ob.Obj, q, o, K.some.inj(Ob.Obj, q, o, (%e2 : {Edit.new(Some{Lk.Edit{j, x, Some{q}}}) == Edit.new(_) : G.Obj()}; {==}))) : K.Yes(Bool.or(t1, En.Homes.are_in(En.Edits.odd(rest, En.Home.odd.if(Lk.Home.keeps(i, _), i, r)), i))); By.bool(t1, b2 => K.Yes(Bool.or(b2, En.Homes.are_in(En.Edits.odd(rest, En.Home.odd.if(b2, i, r)), i))), {==}, odd.keep(rest, Con{i, r}, i, Bo.or.l(En.Home.is_eq(i, i), En.Homes.are_in(r, i), Po.home.same(i))))), eb => e2 => odd.new(rest, En.Home.odd.if(Lk.Home.keeps(j, q), j, r), i, h, a, o, e2))(e)
    case Con{Lk.Edit{+j, +x, None{}}, +rest}:
      -t2 = K.Yes(Bool.or(Lk.Home.keeps(i, o), En.Homes.are_in(En.Edits.odd(rest, r), i)))
      By.bool(En.Home.is_eq(i, j), b3 => @e3: {E.Edited.if(b3, Lk.Edit{j, x, None{}}, E.Edited(rest, i)) == Some{Lk.Edit{h, a, Some{o}}} : E.Edit()} -> t2, e3 => K.none.some(Ob.Obj, t2, o, (%e3 : {Edit.new(Some{Lk.Edit{j, x, None{}}}) == Edit.new(_) : G.Obj()}; {==})), e3 => odd.new(rest, r, i, h, a, o, e3))(e)

def odd.at(gs: G.Reg(), +h: Nt.Home, +o: Ob.Obj, e: {G.Get(gs, h) == Some{o} : G.Obj()}, +os: List<&2, Nt.Home>, d: Tn.Odd(gs, os)) -> K.Yes(Bool.or(Lk.Home.keeps(h, o), En.Homes.are_in(os, h))):
  match gs:
    case Nil{}:
      K.none.some(Ob.Obj, K.Yes(Bool.or(Lk.Home.keeps(h, o), En.Homes.are_in(os, h))), o, e)
    case Con{Nb.Part{+i, +q}, +rest}:
      (a, b) = d
      -t1 = K.Yes(Bool.or(Lk.Home.keeps(h, o), En.Homes.are_in(os, h)))
      By.cmp.of(Lk.Home.cmp(h, i), c => @e2: {G.Its(Lk.Sorted.find.if(Nb.Part, c, Nb.Part{i, q}, u => Lk.Sorted.find(~Nb.Part, ~G.cmp, rest, G.Key(h)))) == Some{o} : G.Obj()} -> t1, ec => e2 => K.none.some(Ob.Obj, t1, o, e2), ec => e2 => (%K.some.inj(Ob.Obj, q, o, e2) : K.Yes(Bool.or(Lk.Home.keeps(h, _), En.Homes.are_in(os, h))); %Equal.sym(Nt.Home, h, i, O.home.eq(h, i, ec)) : K.Yes(Bool.or(Lk.Home.keeps(_, q), En.Homes.are_in(os, _))); a), ec => e2 => odd.at(rest, h, o, e2, os, b))(e)
def T(b: Bool) -> Data:
  {b == True{} : Bool}

# b: whether the home i has an edit
def odd.of(b: Bool, +c: H.Cx, +g: H.Given(c), +i: Nt.Home, +o: Ob.Obj, eb: {Bool.and(En.Homes.are_in(H.Us(c), i), Has(c, i)) == b : Bool}, +e: {Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Hs(c))) == Some{o} : G.Obj()}, ed: {E.Edited(Es(c), i) == E.Edited.if(b, Lk.Edit{i, Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Was(c))), Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Hs(c)))}, None{}) : E.Edit()}) -> T(Bool.or(Lk.Home.keeps(i, o), En.Homes.are_in(En.Edits.odd(Es(c), En.Last.odd(H.Last(c))), i))):
  match b:
    case True{}:
      odd.new(Es(c), En.Last.odd(H.Last(c)), i, i, Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Was(c))), o, (%e : {E.Edited(Es(c), i) == Some{Lk.Edit{i, Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Was(c))), _}} : E.Edit()}; ed))
    case False{}:
      +old = {Equal.trans(G.Obj(), G.Get(H.Reg(c), i), Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Was(c))), Some{o}, Equal.sym(G.Obj(), Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Was(c))), G.Get(H.Reg(c), i), H.was(c, i, g)), Equal.trans(G.Obj(), Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Was(c))), Bui.Seen.obj(Lk.Homes.get(Bui.Seen, i, H.Hs(c))), Some{o}, same(En.Homes.are_in(H.Us(c), i), c, g, i, {==}, eb), e)) : {G.Get(H.Reg(c), i) == Some{o} : G.Obj()}}
      Pn.or.case(Lk.Home.keeps(i, o), En.Homes.are_in(En.Last.odd(H.Last(c)), i), T(Bool.or(Lk.Home.keeps(i, o), En.Homes.are_in(En.Edits.odd(Es(c), En.Last.odd(H.Last(c))), i))), odd.at(H.Reg(c), i, o, old, En.Last.odd(H.Last(c)), H.odd(c, g)), x => Po.in.l(Lk.Home.keeps(i, o), En.Homes.are_in(En.Edits.odd(Es(c), En.Last.odd(H.Last(c))), i), x),
        x => Po.in.r(Lk.Home.keeps(i, o), En.Homes.are_in(En.Edits.odd(Es(c), En.Last.odd(H.Last(c))), i), odd.keep(Es(c), En.Last.odd(H.Last(c)), i, x)))

def odd(gs: G.Reg(), +c: H.Cx, +g: H.Given(c), h: S.All(Nb.Part, gs, x => S.Has(~Nb.Part, ~G.cmp, Prog(c), x))) -> Tn.Odd(gs, En.Edits.odd(Es(c), En.Last.odd(H.Last(c)))):
  match gs:
    case Nil{}:
      Unit{}
    case Con{Nb.Part{+i, +o}, +rest}:
      (a, b) = h
      (odd.of(Bool.and(En.Homes.are_in(H.Us(c), i), Has(c, i)), c, g, i, o, {==}, one.seen(c, i, o, one(c, g, i, o, Po.get.has(Prog(c), i, o, a))), edited(H.Us(c), c, Nil{}, i)), odd(rest, c, g, b))

# The law
# -------

def tested(+c: H.Cx, +g: H.Given(c), +l: Lk.Linked, +k: Nat, +os: List<&2, Nt.Home>) -> K.P2(E.Fair(Es(c), H.Reg(c)), K.P2(La.Program(Prog(c), H.Hs(c), H.Ss(c), Op.Seed.fuel(H.Seed(c)), H.Ds(c)), K.P2(Tn.Odd(Prog(c), En.Edits.odd(Es(c), En.Last.odd(H.Last(c)))), La.Stay(Prog(c), En.Last{l, H.Hs(c), k, H.Ss(c), os, En.Picked.empty()}, H.New(c))))):
  (fair(c, g), ((prog.is(c), ({\{Lk.Homes: +cs => +vs => +ts => +e2 => (+all = {Lk.Homes{cs, vs, ts} : Lk.Homes<Bui.Seen>}; (only(cs, Nt.Side.call{}, all, c, g, e2), (only(vs, Nt.Side.value{}, all, c, g, e2), only(ts, Nt.Side.tree{}, all, c, g, e2)))); \{}} : @hs2: Lk.Homes<Bui.Seen> -> @+e2: {H.Hs(c) == hs2 : Lk.Homes<Bui.Seen>} -> La.Table(hs2, Prog(c))}(H.Hs(c), {==}), (there(H.Ss(c), c, g, (+a = En.Homes.are_held(En.Last.start(H.Last(c)), H.Hs(c), H.Ss(c)); +b = En.Homes.are_there(H.Ss(c), H.Hs(c), En.Engine.defs(H.New(c))); K.and.r(a, b, K.and.l(Bool.and(a, b), En.Homes.are_fine(H.Us(c), H.Hs(c), H.Was(c), H.Ss(c), H.New(c)), H.given.fine(c, g))))), reached(Prog(c), c, g, alls(c))))), (odd(Prog(c), c, g, alls(c)), stay(Prog(c), c, g, l, k, os, alls(c)))))

# the turns of the law are those of c. This stands alone: the kernel in Lean compares the programs
# of two turns as they are written, or goes through the linker
def turns.cx(+n: Op.Seed, +h: Op.Ops(), +ds: List<&2, Bk.Def>, +t: Tn.Turn, +ts: Tn.Turns(), +as: List<&2, Nt.Home>, +js: List<&2, Nt.Home>, +ps: Lk.Homes<Bui.Seen>, +ss: List<&2, Nt.Home>) ->
  {Con{t, ts} == Con{H.One(H.Cx{n, h, ds, t, ts, as, js, ps, ss}), H.Rest(H.Cx{n, h, ds, t, ts, as, js, ps, ss})} : Tn.Turns()}:
  {==}

# LAW: whatever the search proposes, it is the program when it passes the test
def La.a_tested_program(n, h, ds, same, t, ts, kept, as, js, ps, ss, fine, l, k, os):
  tested(H.Cx{n, h, ds, t, ts, as, js, ps, ss}, (same, ((%turns.cx(n, h, ds, t, ts, as, js, ps, ss) : La.Kept(n, h, _); kept), fine)), l, k, os)
