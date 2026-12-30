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
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ../../../Targets/shared/homes.bend as Hm
import ../../../Targets/shared/label.bend as Lb
import ../../../Targets/Wasm/Link/numbers.bend as Nb
import ../../../Targets/Wasm/Link/proofs/num_order.bend as O
import ../../../Targets/shared/proofs/label_sorted.bend as S
import ../../../Targets/Wasm/Link/proofs/num_reg.bend as G
import ../../../Targets/Wasm/Link/proofs/num_edit.bend as E
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as En
import ../core.bend as Co
import ./ops.bend as Op
import ./turns.bend as Tn
import ./laws.bend as La
import ./prog_one.bend as Po
import ../../../Shared/proofs/bools.bend as Pn
import ./prog_looked.bend as Pl
import ./prog_held.bend as H
import ../../../Targets/Wasm/Build/impl.bend as Bui
import ../../../Targets/shared/walk.bend as Wk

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
      False{}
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
  Edits.has(En.Picked.has(H.Marks(c), En.Home.name(i)), Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Was(c))), Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Hs(c))))

def rt.none.if(b: Bool) -> F(Edits.has(b, None{}, None{})):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def rt.none(+c: H.Cx) -> F(Has(c, Nt.Home.rt{})):
  rt.none.if(En.Picked.has(H.Marks(c), En.Home.name(Nt.Home.rt{})))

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

def if.other(x: Bool, -e: Lk.Edit, -r: E.Edit()) -> {E.Edited.if(Bool.and(x, False{}), e, r) == r : E.Edit()}:
  match x:
    case True{}:
      {==}
    case False{}:
      {==}

# b: h is the home i
def edited.if(b: Bool, +c: H.Cx, +h: Nt.Home, +i: Nt.Home, +rest: List<&2, Nt.Home>, +r: Edits(), +eb: {En.Home.is_eq(h, i) == b : Bool}) ->
  {E.Edited.if(Bool.and(En.Homes.are_in(rest, i), Has(c, i)), Lk.Edit{i, Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Was(c))), Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Hs(c)))}, E.Edited.if(Bool.and(Has(c, h), En.Home.is_eq(i, h)), Lk.Edit{h, Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, h, H.Was(c))), Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, h, H.Hs(c)))}, E.Edited(r, i))) == E.Edited.if(Bool.and(Bool.or(b, En.Homes.are_in(rest, i)), Has(c, i)), Lk.Edit{i, Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Was(c))), Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Hs(c)))}, E.Edited(r, i)) : E.Edit()}:
  match b:
    case True{}:
      %Equal.sym(Nt.Home, h, i, Po.home.eq(h, i, eb)) :
        {E.Edited.if(Bool.and(En.Homes.are_in(rest, i), Has(c, i)), Lk.Edit{i, Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Was(c))), Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Hs(c)))}, E.Edited.if(Bool.and(Has(c, _), En.Home.is_eq(i, _)), Lk.Edit{_, Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, _, H.Was(c))), Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, _, H.Hs(c)))}, E.Edited(r, i))) == E.Edited.if(Has(c, i), Lk.Edit{i, Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Was(c))), Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Hs(c)))}, E.Edited(r, i)) : E.Edit()}
      %Equal.sym(Bool, En.Home.is_eq(i, i), True{}, Po.home.same(i)) :
        {E.Edited.if(Bool.and(En.Homes.are_in(rest, i), Has(c, i)), Lk.Edit{i, Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Was(c))), Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Hs(c)))}, E.Edited.if(Bool.and(Has(c, i), _), Lk.Edit{i, Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Was(c))), Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Hs(c)))}, E.Edited(r, i))) == E.Edited.if(Has(c, i), Lk.Edit{i, Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Was(c))), Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Hs(c)))}, E.Edited(r, i)) : E.Edit()}
      if.same(En.Homes.are_in(rest, i), Has(c, i), Lk.Edit{i, Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Was(c))), Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Hs(c)))}, E.Edited(r, i))
    case False{}:
      %Equal.sym(Bool, En.Home.is_eq(i, h), False{}, Pl.home.ne(h, i, eb)) :
        {E.Edited.if(Bool.and(En.Homes.are_in(rest, i), Has(c, i)), Lk.Edit{i, Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Was(c))), Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Hs(c)))}, E.Edited.if(Bool.and(Has(c, h), _), Lk.Edit{h, Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, h, H.Was(c))), Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, h, H.Hs(c)))}, E.Edited(r, i))) == E.Edited.if(Bool.and(En.Homes.are_in(rest, i), Has(c, i)), Lk.Edit{i, Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Was(c))), Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Hs(c)))}, E.Edited(r, i)) : E.Edit()}
      Equal.cong(E.Edit(), E.Edit(), x => E.Edited.if(Bool.and(En.Homes.are_in(rest, i), Has(c, i)), Lk.Edit{i, Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Was(c))), Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Hs(c)))}, x), E.Edited.if(Bool.and(Has(c, h), False{}), Lk.Edit{h, Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, h, H.Was(c))), Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, h, H.Hs(c)))}, E.Edited(r, i)), E.Edited(r, i), if.other(Has(c, h), Lk.Edit{h, Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, h, H.Was(c))), Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, h, H.Hs(c)))}, E.Edited(r, i)))

# FACT: a home that was looked at has its edit, or none when it did not change
def edited(us: List<&2, Nt.Home>, +c: H.Cx, +r: Edits(), +i: Nt.Home) -> {E.Edited(En.Edits.of(us, H.Was(c), H.Hs(c), H.Marks(c), r), i) == E.Edited.if(Bool.and(En.Homes.are_in(us, i), Has(c, i)), Lk.Edit{i, Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Was(c))), Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Hs(c)))}, E.Edited(r, i)) : E.Edit()}:
  match us:
    case Nil{}:
      {==}
    case Con{+h, +rest}:
      +r1 = En.Edits.if(En.Picked.has(H.Marks(c), En.Home.name(h)), h, Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, h, H.Was(c))), Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, h, H.Hs(c))), r)
      Equal.trans(E.Edit(), E.Edited(En.Edits.of(rest, H.Was(c), H.Hs(c), H.Marks(c), r1), i), E.Edited.if(Bool.and(En.Homes.are_in(rest, i), Has(c, i)), Lk.Edit{i, Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Was(c))), Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Hs(c)))}, E.Edited(r1, i)), E.Edited.if(Bool.and(Bool.or(En.Home.is_eq(h, i), En.Homes.are_in(rest, i)), Has(c, i)), Lk.Edit{i, Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Was(c))), Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Hs(c)))}, E.Edited(r, i)),
        edited(rest, c, r1, i),
        (%Equal.sym(E.Edit(), E.Edited(r1, i), E.Edited.if(Bool.and(Has(c, h), En.Home.is_eq(i, h)), Lk.Edit{h, Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, h, H.Was(c))), Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, h, H.Hs(c)))}, E.Edited(r, i)), one.edited(En.Picked.has(H.Marks(c), En.Home.name(h)), Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, h, H.Was(c))), Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, h, H.Hs(c))), h, r, i)) :
          {E.Edited.if(Bool.and(En.Homes.are_in(rest, i), Has(c, i)), Lk.Edit{i, Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Was(c))), Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Hs(c)))}, _) == E.Edited.if(Bool.and(Bool.or(En.Home.is_eq(h, i), En.Homes.are_in(rest, i)), Has(c, i)), Lk.Edit{i, Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Was(c))), Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Hs(c)))}, E.Edited(r, i)) : E.Edit()};
         edited.if(En.Home.is_eq(h, i), c, h, i, rest, r, {==})))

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
      Empty.absurd({E.Edited.if(True{}, e, r) == None{} : E.Edit()}, n({==})({==}))
    case True{} False{}:
      q
    case False{} True{}:
      q
    case False{} False{}:
      q

# a home that is a def is there once, and the runtime has no edit
def twice(h: Nt.Home, +c: H.Cx, +rest: List<&2, Nt.Home>, once: F(Bool.and(E.Def.is(h), En.Homes.are_in(rest, h))), has: T(Has(c, h)), in: T(En.Homes.are_in(rest, h))) -> Empty:
  match h:
    case Nt.Home.def{+s, +k}:
      Pl.not.both(En.Homes.are_in(rest, Nt.Home.def{s, k}), in, once, Empty)
    case Nt.Home.rt{}:
      Pl.not.both(Has(c, Nt.Home.rt{}), has, rt.none(c), Empty)

# the homes js of the list us, after the edit of the home h, which is not in it again
def quiet.more(js: List<&2, Nt.Home>, +us: List<&2, Nt.Home>, +c: H.Cx, +h: Nt.Home, +r: Edits(), +once: F(Bool.and(E.Def.is(h), En.Homes.are_in(us, h))), s: H.Sub(js, us), q: Quiet(js, r)) -> Quiet(js, En.Edits.if(En.Picked.has(H.Marks(c), En.Home.name(h)), h, Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, h, H.Was(c))), Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, h, H.Hs(c))), r)):
  match js:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      (a, b) = s
      (x, y) = q
      ((%Equal.sym(E.Edit(), E.Edited(En.Edits.if(En.Picked.has(H.Marks(c), En.Home.name(h)), h, Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, h, H.Was(c))), Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, h, H.Hs(c))), r), j), E.Edited.if(Bool.and(Has(c, h), En.Home.is_eq(j, h)), Lk.Edit{h, Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, h, H.Was(c))), Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, h, H.Hs(c)))}, E.Edited(r, j)), one.edited(En.Picked.has(H.Marks(c), En.Home.name(h)), Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, h, H.Was(c))), Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, h, H.Hs(c))), h, r, j)) : {_ == None{} : E.Edit()};
        and.none(Has(c, h), En.Home.is_eq(j, h), Lk.Edit{h, Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, h, H.Was(c))), Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, h, H.Hs(c)))}, E.Edited(r, j), u => v => twice(h, c, us, once, u, (%Po.home.eq(j, h, v) : T(En.Homes.are_in(us, _)); a)), x)), quiet.more(rest, us, c, h, r, once, b, y))

def fair.if(b: Bool, o: G.Obj(), p: G.Obj(), +h: Nt.Home, +r: Edits(), -g: G.Reg(), d: (T(Edits.has(b, o, p)) -> T(E.Def.is(h))), e: {G.Get(g, h) == o : G.Obj()}, q: {E.Edited(r, h) == None{} : E.Edit()}, f: E.Fair(r, g)) -> E.Fair(En.Edits.if(b, h, o, p, r), g):
  match b o p:
    case False{} Some{_} Some{_}:
      f
    case False{} Some{_} None{}:
      (d({==}), (e, (q, f)))
    case False{} None{} Some{_}:
      (d({==}), (e, (q, f)))
    case False{} None{} None{}:
      f
    case True{} Some{_} Some{_}:
      (d({==}), (e, (q, f)))
    case True{} Some{_} None{}:
      (d({==}), (e, (q, f)))
    case True{} None{} Some{_}:
      (d({==}), (e, (q, f)))
    case True{} None{} None{}:
      f

def has.def(h: Nt.Home, +c: H.Cx, e: T(Has(c, h))) -> T(E.Def.is(h)):
  match h:
    case Nt.Home.def{_, _}:
      {==}
    case Nt.Home.rt{}:
      Pl.not.both(Has(c, Nt.Home.rt{}), e, rt.none(c), T(False{}))

def fair.of(us: List<&2, Nt.Home>, +c: H.Cx, +g: H.Given(c), +r: Edits(), once: Pl.Once(us), q: Quiet(us, r), +f: E.Fair(r, H.Reg(c))) -> E.Fair(En.Edits.of(us, H.Was(c), H.Hs(c), H.Marks(c), r), H.Reg(c)):
  match us:
    case Nil{}:
      f
    case Con{+h, +rest}:
      (+o1, o2) = once
      (q1, q2) = q
      fair.of(rest, c, g, En.Edits.if(En.Picked.has(H.Marks(c), En.Home.name(h)), h, Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, h, H.Was(c))), Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, h, H.Hs(c))), r), o2, quiet.more(rest, rest, c, h, r, o1, H.sub.refl(rest), q2),
        fair.if(En.Picked.has(H.Marks(c), En.Home.name(h)), Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, h, H.Was(c))), Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, h, H.Hs(c))), h, r, H.Reg(c), x => has.def(h, c, x), Equal.sym(G.Obj(), Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, h, H.Was(c))), G.Get(H.Reg(c), h), H.was(c, h, g)), q1, f))

# the edits of the compile
def Es(+c: H.Cx) -> Edits():
  En.Edits.of(H.Us(c), H.Was(c), H.Hs(c), H.Marks(c), Nil{})

# FACT: each home that has an edit has one, with the object that it had
def fair(+c: H.Cx, +g: H.Given(c)) -> E.Fair(Es(c), H.Reg(c)):
  fair.of(H.Us(c), c, g, Nil{}, Pl.once.is(En.Names.homes(En.Picked.names(H.Marks(c)), H.Js(c)), Hm.Homes.none(Unit)), quiet.none(H.Us(c)), Unit{})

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
    case False{} Some{+x} None{}:
      K.ft({Some{x} == None{} : G.Obj()}, e)
    case False{} None{} Some{+y}:
      K.ft({None{} == Some{y} : G.Obj()}, e)
    case False{} None{} None{}:
      {==}
    case True{} Some{+x} Some{+y}:
      K.ft({Some{x} == Some{y} : G.Obj()}, e)
    case True{} Some{+x} None{}:
      K.ft({Some{x} == None{} : G.Obj()}, e)
    case True{} None{} Some{+y}:
      K.ft({None{} == Some{y} : G.Obj()}, e)
    case True{} None{} None{}:
      {==}

# without a mark the engine has the same object, before and now
def same.object(m: Maybe<&2, Wk.Seen<Ob.Obj>>, l: Maybe<&2, Wk.Seen<Ob.Obj>>, +c: H.Cx, +g: H.Given(c), +i: Nt.Home, +em: {Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Was(c)) == m : Maybe<&2, Wk.Seen<Ob.Obj>>}, +el: {Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Hs(c)) == l : Maybe<&2, Wk.Seen<Ob.Obj>>}, n: F(En.Picked.has(H.Marks(c), En.Home.name(i))), a: T(Maybe.is_some(&2, Ob.Obj, Wk.Seen.obj(Ob.Obj, m))), b: T(Maybe.is_some(&2, Ob.Obj, Wk.Seen.obj(Ob.Obj, l)))) -> {Wk.Seen.obj(Ob.Obj, m) == Wk.Seen.obj(Ob.Obj, l) : G.Obj()}:
  match m l:
    case Some{Wk.Seen{+o, +r, +p}} Some{Wk.Seen{+q, +r2, +p2}}:
      +x = {H.object.asks(H.Asks(c), H.Seed(c), H.Ops(c), i, o, H.quiet.object(i, o, H.Last(c), H.Old(c), H.stays.quiet(i, o, H.Last(c), H.Old(c), n, H.was.stays(c, i, g, Wk.Seen{o, r, p}, o, em, {==})))) : {En.Engine.object(i, H.New(c)) == Some{o} : G.Obj()}}
      Equal.trans(G.Obj(), Some{o}, En.Engine.object(i, H.New(c)), Some{q}, Equal.sym(G.Obj(), En.Engine.object(i, H.New(c)), Some{o}, x), H.object(c, i, g, Wk.Seen{q, r2, p2}, q, el, {==}))
    case Some{Wk.Seen{+o, _, _}} None{}:
      K.ff({Some{o} == None{} : G.Obj()}, b)
    case None{} +l0:
      K.ff({None{} == Wk.Seen.obj(Ob.Obj, l0) : G.Obj()}, a)

def same.out(i: Nt.Home, +c: H.Cx, e: F(En.Homes.are_in(H.Us(c), i))) -> {Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Was(c))) == Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Hs(c))) : G.Obj()}:
  match i:
    case Nt.Home.rt{}:
      {==}
    case Nt.Home.def{+s, +k}:
      +j = {Nt.Home.def{s, k} : Nt.Home}
      Equal.cong(Maybe<&2, Wk.Seen<Ob.Obj>>, G.Obj(), m => Wk.Seen.obj(Ob.Obj, m), Hm.Homes.get(Wk.Seen<Ob.Obj>, j, H.Was(c)), Hm.Homes.get(Wk.Seen<Ob.Obj>, j, H.Hs(c)), Equal.sym(Maybe<&2, Wk.Seen<Ob.Obj>>, Hm.Homes.get(Wk.Seen<Ob.Obj>, j, H.Hs(c)), Hm.Homes.get(Wk.Seen<Ob.Obj>, j, H.Was(c)), H.new.out(c, j, {==}, e)))

def same(b: Bool, +c: H.Cx, +g: H.Given(c), +i: Nt.Home, eb: {En.Homes.are_in(H.Us(c), i) == b : Bool}, n: F(Bool.and(b, Has(c, i)))) -> {Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Was(c))) == Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Hs(c))) : G.Obj()}:
  match b:
    case True{}:
      same.if(En.Picked.has(H.Marks(c), En.Home.name(i)), Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Was(c))), Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Hs(c))), n, x => y => z => same.object(Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Was(c)), Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Hs(c)), c, g, i, {==}, {==}, x, y, z))
    case False{}:
      same.out(i, c, eb)

# b: whether the home i has an edit
def reg.if(b: Bool, +c: H.Cx, +g: H.Given(c), +i: Nt.Home, eb: {Bool.and(En.Homes.are_in(H.Us(c), i), Has(c, i)) == b : Bool}, s: E.Says(Es(c), H.Reg(c), i, 0n, Ob.Body.filler(), E.Edited.if(b, Lk.Edit{i, Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Was(c))), Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Hs(c)))}, None{}))) -> {G.After(Es(c), i, G.Get(H.Reg(c), i)) == Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Hs(c))) : G.Obj()}:
  match b s:
    case True{} Tuple{_, Tuple{_, Tuple{a, _}}}:
      a
    case False{} Tuple{_, Tuple{_, a}}:
      Equal.trans(G.Obj(), G.After(Es(c), i, G.Get(H.Reg(c), i)), G.Get(H.Reg(c), i), Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Hs(c))), a, Equal.trans(G.Obj(), G.Get(H.Reg(c), i), Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Was(c))), Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Hs(c))), Equal.sym(G.Obj(), Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Was(c))), G.Get(H.Reg(c), i), H.was(c, i, g)), same(En.Homes.are_in(H.Us(c), i), c, g, i, {==}, eb)))

# FACT: the new program has the objects of the new table
def reg(+c: H.Cx, +g: H.Given(c), +i: Nt.Home) -> {G.Get(Prog(c), i) == Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Hs(c))) : G.Obj()}:
  Equal.trans(G.Obj(), G.Get(Prog(c), i), G.After(Es(c), i, G.Get(H.Reg(c), i)), Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Hs(c))), G.edits.get(Es(c), H.Reg(c), i, old.is(c)),
    reg.if(Bool.and(En.Homes.are_in(H.Us(c), i), Has(c, i)), c, g, i, {==}, (%edited(H.Us(c), c, Nil{}, i) : E.Says(Es(c), H.Reg(c), i, 0n, Ob.Body.filler(), _); E.says(Es(c), H.Reg(c), i, 0n, Ob.Body.filler(), fair(c, g)))))

# One home of it
# --------------

def One(+c: H.Cx, +i: Nt.Home, +o: Ob.Obj) -> Data:
  K.P2({H.Obj(c, i) == Some{o} : G.Obj()}, K.P2({Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Hs(c))) == Some{o} : G.Obj()}, K.P2(T(En.Seen.is_held(Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Hs(c)), i, H.Hs(c), H.Ss(c))), K.P2(T(En.Homes.are_there(Ob.Obj.homes(o, Nil{}), H.Hs(c), En.Engine.defs(H.New(c)))), {En.Engine.object(i, H.New(c)) == Some{o} : G.Obj()}))))

def Found(m: Maybe<&2, Wk.Seen<Ob.Obj>>, +o: Ob.Obj) -> Data:
  Sigma<&2, &2, Nat, r => Sigma<&2, &2, Maybe<&2, Nt.Home>, p => {m == Some{Wk.Seen{o, r, p}} : Maybe<&2, Wk.Seen<Ob.Obj>>}>>

def found(m: Maybe<&2, Wk.Seen<Ob.Obj>>, +o: Ob.Obj, e: {Wk.Seen.obj(Ob.Obj, m) == Some{o} : G.Obj()}) -> Found(m, o):
  match m:
    case Some{Wk.Seen{+q, +r, +p}}:
      (r, (p, Equal.cong(Ob.Obj, Maybe<&2, Wk.Seen<Ob.Obj>>, x => Some{Wk.Seen{x, r, p}}, q, o, K.some.inj(Ob.Obj, q, o, e))))
    case None{}:
      K.none.some(Ob.Obj, Found(None{}, o), o, e)

def one.of(+c: H.Cx, +g: H.Given(c), +i: Nt.Home, +o: Ob.Obj, e: {Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Hs(c))) == Some{o} : G.Obj()}, f: Found(Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Hs(c)), o)) -> One(c, i, o):
  match f:
    case Tuple{+r, Tuple{+p, +q}}:
      +ob = {H.object(c, i, g, Wk.Seen{o, r, p}, o, q, {==}) : {En.Engine.object(i, H.New(c)) == Some{o} : G.Obj()}}
      (H.compiled(c, i, g, o, ob), (e, (H.held(c, i, g, o, r, p, q), (H.there(c, i, g, o, r, p, q), ob))))

def one(+c: H.Cx, +g: H.Given(c), +i: Nt.Home, +o: Ob.Obj, e: {G.Get(Prog(c), i) == Some{o} : G.Obj()}) -> One(c, i, o):
  +s = {Equal.trans(G.Obj(), Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Hs(c))), G.Get(Prog(c), i), Some{o}, Equal.sym(G.Obj(), G.Get(Prog(c), i), Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Hs(c))), reg(c, g, i)), e) : {Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Hs(c))) == Some{o} : G.Obj()}}
  one.of(c, g, i, o, s, found(Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Hs(c)), o, s))

def one.made(-c: H.Cx, -i: Nt.Home, -o: Ob.Obj, x: One(c, i, o)) -> {H.Obj(c, i) == Some{o} : G.Obj()}:
  (a, _) = x
  a

def one.seen(-c: H.Cx, -i: Nt.Home, -o: Ob.Obj, x: One(c, i, o)) -> {Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Hs(c))) == Some{o} : G.Obj()}:
  (_, (a, _)) = x
  a

def one.held(-c: H.Cx, -i: Nt.Home, -o: Ob.Obj, x: One(c, i, o)) -> T(En.Seen.is_held(Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Hs(c)), i, H.Hs(c), H.Ss(c))):
  (_, (_, (a, _))) = x
  a

def one.there(-c: H.Cx, -i: Nt.Home, -o: Ob.Obj, x: One(c, i, o)) -> T(En.Homes.are_there(Ob.Obj.homes(o, Nil{}), H.Hs(c), En.Engine.defs(H.New(c)))):
  (_, (_, (_, (a, _)))) = x
  a

def one.object(-c: H.Cx, -i: Nt.Home, -o: Ob.Obj, x: One(c, i, o)) -> {En.Engine.object(i, H.New(c)) == Some{o} : G.Obj()}:
  (_, (_, (_, (_, a)))) = x
  a

# It misses no home
# -----------------

def obj.some(m: Maybe<&2, Wk.Seen<Ob.Obj>>, e: T(Maybe.is_some(&2, Wk.Seen<Ob.Obj>, m))) -> T(Maybe.is_some(&2, Ob.Obj, Wk.Seen.obj(Ob.Obj, m))):
  match m:
    case Some{Wk.Seen{_, _, _}}:
      {==}
    case None{}:
      e

def prog.has(+c: H.Cx, +g: H.Given(c), +j: Nt.Home, e: T(Wk.Homes.has(Wk.Seen<Ob.Obj>, j, H.Hs(c)))) -> T(Po.Prog(Prog(c), j)):
  %Equal.sym(G.Obj(), G.Get(Prog(c), j), Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, j, H.Hs(c))), reg(c, g, j)) : T(Maybe.is_some(&2, Ob.Obj, _))
  obj.some(Hm.Homes.get(Wk.Seen<Ob.Obj>, j, H.Hs(c)), e)

def prog.if(b: Bool, +c: H.Cx, +g: H.Given(c), +j: Nt.Home, +eb: {Po.Prog(Prog(c), j) == b : Bool}, a: T(Pl.Fits(j, H.Hs(c), En.Engine.defs(H.New(c))))) -> La.Unless(b, {H.Obj(c, j) == None{} : G.Obj()}):
  match b:
    case True{}:
      Unit{}
    case False{}:
      Pn.or.case(Wk.Homes.has(Wk.Seen<Ob.Obj>, j, H.Hs(c)), En.Home.is_free(j, En.Engine.defs(H.New(c))), {H.Obj(c, j) == None{} : G.Obj()}, a, x => Pl.not.both(Po.Prog(Prog(c), j), prog.has(c, g, j, x), eb, {H.Obj(c, j) == None{} : G.Obj()}), x => H.free.none(c, j, g, x))

def there(js: List<&2, Nt.Home>, +c: H.Cx, +g: H.Given(c), +a: T(En.Homes.are_there(js, H.Hs(c), En.Engine.defs(H.New(c))))) -> La.There(js, Prog(c), Op.Seed.fuel(H.Seed(c)), H.Ds(c)):
  match js:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      +f = Pl.Fits(j, H.Hs(c), En.Engine.defs(H.New(c)))
      (prog.if(Po.Prog(Prog(c), j), c, g, j, {==}, K.and.l(f, En.Homes.are_there(rest, H.Hs(c), En.Engine.defs(H.New(c))), a)), there(rest, c, g, K.and.r(f, En.Homes.are_there(rest, H.Hs(c), En.Engine.defs(H.New(c))), a)))

def only.if(b: Bool, +s: Nt.Side, +k: List<&2, Word(8n)>, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +c: H.Cx, +g: H.Given(c), e: {H.Hs(c) == hs : Hm.Homes<Wk.Seen<Ob.Obj>>}, eb: {Wk.Homes.has(Wk.Seen<Ob.Obj>, Nt.Home.def{s, k}, hs) == b : Bool}) -> La.Unless(Bool.not(b), T(Po.Prog(Prog(c), Nt.Home.def{s, k}))):
  match b:
    case True{}:
      prog.has(c, g, Nt.Home.def{s, k}, (%Equal.sym(Hm.Homes<Wk.Seen<Ob.Obj>>, H.Hs(c), hs, e) : T(Wk.Homes.has(Wk.Seen<Ob.Obj>, Nt.Home.def{s, k}, _)); eb))
    case False{}:
      Unit{}

def only(t: Nm.Trie<Wk.Seen<Ob.Obj>>, +s: Nt.Side, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +c: H.Cx, +g: H.Given(c), +e: {H.Hs(c) == hs : Hm.Homes<Wk.Seen<Ob.Obj>>}) -> La.Only(t, s, hs, Prog(c)):
  match t:
    case Nm.Trie.empty{}:
      Unit{}
    case Nm.Trie.node{_, +k, _, +lo, +hi}:
      (only.if(Wk.Homes.has(Wk.Seen<Ob.Obj>, Nt.Home.def{s, k}, hs), s, k, hs, c, g, e, {==}), (only(lo, s, hs, c, g, e), only(hi, s, hs, c, g, e)))

def table(hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +c: H.Cx, +g: H.Given(c), +e: {H.Hs(c) == hs : Hm.Homes<Wk.Seen<Ob.Obj>>}) -> La.Table(hs, Prog(c)):
  match hs:
    case Hm.Homes{+cs, +vs, +ts}:
      +all = {Hm.Homes{cs, vs, ts} : Hm.Homes<Wk.Seen<Ob.Obj>>}
      (only(cs, Nt.Side.call{}, all, c, g, e), (only(vs, Nt.Side.value{}, all, c, g, e), only(ts, Nt.Side.tree{}, all, c, g, e)))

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
      (one.made(c, i, o, x), (one.seen(c, i, o, x), (one.held(c, i, o, x), (there(Ob.Obj.homes(o, Nil{}), c, g, one.there(c, i, o, x)), reached(rest, c, g, b)))))

def stay(gs: G.Reg(), +c: H.Cx, +g: H.Given(c), +l: Lk.Linked, +k: Nat, +os: List<&2, Nt.Home>, h: S.All(Nb.Part, gs, x => S.Has(~Nb.Part, ~G.cmp, Prog(c), x))) -> La.Stay(gs, Co.Last{l, H.Hs(c), k, H.Ss(c), os, En.Picked.empty()}, H.New(c)):
  match gs:
    case Nil{}:
      Unit{}
    case Con{Nb.Part{+i, +o}, +rest}:
      (a, b) = h
      +x = {one(c, g, i, o, Po.get.has(Prog(c), i, o, a)) : One(c, i, o)}
      ((one.seen(c, i, o, x), (one.held(c, i, o, x), (one.object(c, i, o, x), one.there(c, i, o, x)))), stay(rest, c, g, l, k, os, b))

# Hidden functions
# ----------------

def odd.add(b: Bool, +h: Nt.Home, +r: List<&2, Nt.Home>, +i: Nt.Home, e: T(En.Homes.are_in(r, i))) -> T(En.Homes.are_in(En.Home.odd.if(b, h, r), i)):
  match b:
    case True{}:
      e
    case False{}:
      Po.in.r(En.Home.is_eq(h, i), En.Homes.are_in(r, i), e)

# a home stays in the list
def odd.keep(es: Edits(), +r: List<&2, Nt.Home>, +i: Nt.Home, e: T(En.Homes.are_in(r, i))) -> T(En.Homes.are_in(En.Edits.odd(es, r), i)):
  match es:
    case Nil{}:
      e
    case Con{Lk.Edit{+h, _, Some{+o}}, +rest}:
      odd.keep(rest, En.Home.odd.if(Lk.Home.keeps(h, o), h, r), i, odd.add(Lk.Home.keeps(h, o), h, r, i, e))
    case Con{Lk.Edit{_, _, None{}}, +rest}:
      odd.keep(rest, r, i, e)

def Edit.new(e: E.Edit()) -> G.Obj():
  match e:
    case Some{Lk.Edit{_, _, p}}:
      p
    case None{}:
      None{}

# b: the home i keeps its hidden functions
def odd.here(b: Bool, +rest: Edits(), +r: List<&2, Nt.Home>, +i: Nt.Home) -> T(Bool.or(b, En.Homes.are_in(En.Edits.odd(rest, En.Home.odd.if(b, i, r)), i))):
  match b:
    case True{}:
      {==}
    case False{}:
      odd.keep(rest, Con{i, r}, i, Po.in.l(En.Home.is_eq(i, i), En.Homes.are_in(r, i), Po.home.same(i)))

# b: the first edit is the one of the home i
def odd.some(b: Bool, +j: Nt.Home, +x: G.Obj(), +q: Ob.Obj, +rest: Edits(), +r: List<&2, Nt.Home>, +i: Nt.Home, -h: Nt.Home, -a: G.Obj(), +o: Ob.Obj, eb: {En.Home.is_eq(i, j) == b : Bool}, e: {E.Edited.if(b, Lk.Edit{j, x, Some{q}}, E.Edited(rest, i)) == Some{Lk.Edit{h, a, Some{o}}} : E.Edit()},
  more: ({E.Edited(rest, i) == Some{Lk.Edit{h, a, Some{o}}} : E.Edit()} -> T(Bool.or(Lk.Home.keeps(i, o), En.Homes.are_in(En.Edits.odd(rest, En.Home.odd.if(Lk.Home.keeps(j, q), j, r)), i))))) -> T(Bool.or(Lk.Home.keeps(i, o), En.Homes.are_in(En.Edits.odd(rest, En.Home.odd.if(Lk.Home.keeps(j, q), j, r)), i))):
  match b:
    case True{}:
      %Po.home.eq(i, j, eb) : T(Bool.or(Lk.Home.keeps(i, o), En.Homes.are_in(En.Edits.odd(rest, En.Home.odd.if(Lk.Home.keeps(_, q), _, r)), i)))
      %Equal.sym(Ob.Obj, q, o, K.some.inj(Ob.Obj, q, o, Equal.cong(E.Edit(), G.Obj(), y => Edit.new(y), Some{Lk.Edit{j, x, Some{q}}}, Some{Lk.Edit{h, a, Some{o}}}, e))) : T(Bool.or(Lk.Home.keeps(i, o), En.Homes.are_in(En.Edits.odd(rest, En.Home.odd.if(Lk.Home.keeps(i, _), i, r)), i)))
      odd.here(Lk.Home.keeps(i, o), rest, r, i)
    case False{}:
      more(e)

def odd.none(b: Bool, -j: Nt.Home, +x: G.Obj(), +rest: Edits(), +r: List<&2, Nt.Home>, +i: Nt.Home, -h: Nt.Home, -a: G.Obj(), +o: Ob.Obj, e: {E.Edited.if(b, Lk.Edit{j, x, None{}}, E.Edited(rest, i)) == Some{Lk.Edit{h, a, Some{o}}} : E.Edit()},
  more: ({E.Edited(rest, i) == Some{Lk.Edit{h, a, Some{o}}} : E.Edit()} -> T(Bool.or(Lk.Home.keeps(i, o), En.Homes.are_in(En.Edits.odd(rest, r), i))))) -> T(Bool.or(Lk.Home.keeps(i, o), En.Homes.are_in(En.Edits.odd(rest, r), i))):
  match b:
    case True{}:
      K.none.some(Ob.Obj, T(Bool.or(Lk.Home.keeps(i, o), En.Homes.are_in(En.Edits.odd(rest, r), i))), o, Equal.cong(E.Edit(), G.Obj(), y => Edit.new(y), Some{Lk.Edit{j, x, None{}}}, Some{Lk.Edit{h, a, Some{o}}}, e))
    case False{}:
      more(e)

# a home with a new object is in the list when this names hidden functions of others
def odd.new(es: Edits(), +r: List<&2, Nt.Home>, +i: Nt.Home, -h: Nt.Home, -a: G.Obj(), +o: Ob.Obj, e: {E.Edited(es, i) == Some{Lk.Edit{h, a, Some{o}}} : E.Edit()}) -> T(Bool.or(Lk.Home.keeps(i, o), En.Homes.are_in(En.Edits.odd(es, r), i))):
  match es:
    case Nil{}:
      K.none.some(Lk.Edit, T(Bool.or(Lk.Home.keeps(i, o), En.Homes.are_in(En.Edits.odd(Nil{}, r), i))), Lk.Edit{h, a, Some{o}}, e)
    case Con{Lk.Edit{+j, +x, Some{+q}}, +rest}:
      odd.some(En.Home.is_eq(i, j), j, x, q, rest, r, i, h, a, o, {==}, e, y => odd.new(rest, En.Home.odd.if(Lk.Home.keeps(j, q), j, r), i, h, a, o, y))
    case Con{Lk.Edit{+j, +x, None{}}, +rest}:
      odd.none(En.Home.is_eq(i, j), j, x, rest, r, i, h, a, o, e, y => odd.new(rest, r, i, h, a, o, y))

def odd.if(c: Cmp, +h: Nt.Home, +i: Nt.Home, +q: Ob.Obj, +o: Ob.Obj, -m: Maybe<&2, Nb.Part>, +os: List<&2, Nt.Home>, ec: {Lk.Home.cmp(h, i) == c : Cmp}, e: {G.Its(Lb.Sorted.find.if(Nb.Part, c, Nb.Part{i, q}, u => m)) == Some{o} : G.Obj()}, a: T(Bool.or(Lk.Home.keeps(i, q), En.Homes.are_in(os, i))),
  more: ({G.Its(m) == Some{o} : G.Obj()} -> T(Bool.or(Lk.Home.keeps(h, o), En.Homes.are_in(os, h))))) -> T(Bool.or(Lk.Home.keeps(h, o), En.Homes.are_in(os, h))):
  match c:
    case LT{}:
      K.none.some(Ob.Obj, T(Bool.or(Lk.Home.keeps(h, o), En.Homes.are_in(os, h))), o, e)
    case EQ{}:
      %K.some.inj(Ob.Obj, q, o, e) : T(Bool.or(Lk.Home.keeps(h, _), En.Homes.are_in(os, h)))
      %Equal.sym(Nt.Home, h, i, O.home.eq(h, i, ec)) : T(Bool.or(Lk.Home.keeps(_, q), En.Homes.are_in(os, _)))
      a
    case GT{}:
      more(e)

def odd.at(gs: G.Reg(), +h: Nt.Home, +o: Ob.Obj, e: {G.Get(gs, h) == Some{o} : G.Obj()}, +os: List<&2, Nt.Home>, d: Tn.Odd(gs, os)) -> T(Bool.or(Lk.Home.keeps(h, o), En.Homes.are_in(os, h))):
  match gs:
    case Nil{}:
      K.none.some(Ob.Obj, T(Bool.or(Lk.Home.keeps(h, o), En.Homes.are_in(os, h))), o, e)
    case Con{Nb.Part{+i, +q}, +rest}:
      (a, b) = d
      odd.if(Lk.Home.cmp(h, i), h, i, q, o, Lb.Sorted.find(~Nb.Part, ~G.cmp, rest, G.Key(h)), os, {==}, e, a, x => odd.at(rest, h, o, x, os, b))

# b: whether the home i has an edit
def odd.of(b: Bool, +c: H.Cx, +g: H.Given(c), +i: Nt.Home, +o: Ob.Obj, eb: {Bool.and(En.Homes.are_in(H.Us(c), i), Has(c, i)) == b : Bool}, +e: {Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Hs(c))) == Some{o} : G.Obj()}, ed: {E.Edited(Es(c), i) == E.Edited.if(b, Lk.Edit{i, Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Was(c))), Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Hs(c)))}, None{}) : E.Edit()}) -> T(Bool.or(Lk.Home.keeps(i, o), En.Homes.are_in(En.Edits.odd(Es(c), En.Last.odd(H.Last(c))), i))):
  match b:
    case True{}:
      odd.new(Es(c), En.Last.odd(H.Last(c)), i, i, Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Was(c))), o, (%e : {E.Edited(Es(c), i) == Some{Lk.Edit{i, Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Was(c))), _}} : E.Edit()}; ed))
    case False{}:
      +old = {Equal.trans(G.Obj(), G.Get(H.Reg(c), i), Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Was(c))), Some{o}, Equal.sym(G.Obj(), Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Was(c))), G.Get(H.Reg(c), i), H.was(c, i, g)), Equal.trans(G.Obj(), Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Was(c))), Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, H.Hs(c))), Some{o}, same(En.Homes.are_in(H.Us(c), i), c, g, i, {==}, eb), e)) : {G.Get(H.Reg(c), i) == Some{o} : G.Obj()}}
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

def tested(+c: H.Cx, +g: H.Given(c), +l: Lk.Linked, +k: Nat, +os: List<&2, Nt.Home>) -> K.P2(E.Fair(Es(c), H.Reg(c)), K.P2(La.Program(Prog(c), H.Hs(c), H.Ss(c), Op.Seed.fuel(H.Seed(c)), H.Ds(c)), K.P2(Tn.Odd(Prog(c), En.Edits.odd(Es(c), En.Last.odd(H.Last(c)))), La.Stay(Prog(c), Co.Last{l, H.Hs(c), k, H.Ss(c), os, En.Picked.empty()}, H.New(c))))):
  (fair(c, g), ((prog.is(c), (table(H.Hs(c), c, g, {==}), (there(H.Ss(c), c, g, H.starts.there(c, g)), reached(Prog(c), c, g, alls(c))))), (odd(Prog(c), c, g, alls(c)), stay(Prog(c), c, g, l, k, os, alls(c)))))

# the turns of the law are those of c. This stands alone: the kernel in Lean compares the programs
# of two turns as they are written, or goes through the linker
def turns.cx(+n: Op.Seed, +h: Op.Ops(), +ds: List<&2, Bk.Def>, +t: Tn.Turn, +ts: Tn.Turns(), +as: List<&2, Nt.Home>, +js: List<&2, Nt.Home>, +ps: Hm.Homes<Wk.Seen<Ob.Obj>>, +ss: List<&2, Nt.Home>) ->
  {Con{t, ts} == Con{H.One(H.Cx{n, h, ds, t, ts, as, js, ps, ss}), H.Rest(H.Cx{n, h, ds, t, ts, as, js, ps, ss})} : Tn.Turns()}:
  {==}

# LAW: whatever the search proposes, it is the program when it passes the test
def La.a_tested_program(n, h, ds, same, t, ts, kept, as, js, ps, ss, fine, l, k, os):
  tested(H.Cx{n, h, ds, t, ts, as, js, ps, ss}, (same, ((%turns.cx(n, h, ds, t, ts, as, js, ps, ss) : La.Kept(n, h, _); kept), fine)), l, k, os)
