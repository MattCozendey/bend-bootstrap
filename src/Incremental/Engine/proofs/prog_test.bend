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
import ../../../Targets/shared/homes.bend as Hm
import ../../../Targets/Wasm/Link/numbers.bend as Nb
import ../../../Targets/shared/proofs/home_order.bend as O
import ../../../Targets/shared/proofs/label_sorted.bend as S
import ../../../Targets/shared/proofs/registry.bend as G
import ../../../Shared/proofs/kit.bend as K
import ../core.bend as Co
import ./ops.bend as Op
import ./turns.bend as Tn
import ./laws.bend as La
import ./prog_one.bend as Po
import ../../../Shared/proofs/bools.bend as Pn
import ./prog_looked.bend as Pl
import ./prog_held.bend as H
import ../../../Targets/shared/walk.bend as Wk
import ../../../Compiler/Native/proofs/same.bend as Same
import ../../../Targets/shared/proofs/walk_ends.bend as We
import ../../../Targets/shared/backend.bend as Be
import ../../../Targets/shared/parts.bend as Pt
import ../../../Targets/shared/proofs/turns.bend as Tu
import ../../../Compiler/shared.bend as Cfg
import ./owed.bend as Ow

def T(b: Bool) -> Data:
  {b == True{} : Bool}

def F(b: Bool) -> Data:
  {b == False{} : Bool}

def Edits(-TO: Data) -> Data:
  List<&2, Be.Edit<TO>>

# One edit
# --------

# whether a home gets an edit: it changed, or its def has a mark
def Edits.has(-TO: Data, mark: Bool, o: Maybe<&2, TO>, p: Maybe<&2, TO>) -> Bool:
  match mark o p:
    case False{} Some{_} Some{_}:
      False{}
    case _ None{} None{}:
      False{}
    case _ _ _:
      True{}

def one.found(-TO: Data, b: Bool, o: Maybe<&2, TO>, p: Maybe<&2, TO>, +h: Nt.Home, +r: Edits(TO), +i: Nt.Home) -> {Tu.Edited(TO, Be.Edits.if(TO, b, h, o, p, r), i) == Tu.Edited.if(TO, Bool.and(Edits.has(TO, b, o, p), Cmp.is_eq(Hm.Home.cmp(i, h))), Be.Edit{h, o, p}, Tu.Edited(TO, r, i)) : Maybe<&2, Be.Edit<TO>>}:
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

def one.edited(-TO: Data, b: Bool, o: Maybe<&2, TO>, p: Maybe<&2, TO>, +h: Nt.Home, +r: Edits(TO), +i: Nt.Home) -> {Tu.Edited(TO, Be.Edits.if(TO, b, h, o, p, r), i) == Tu.Edited.if(TO, Bool.and(Edits.has(TO, b, o, p), Nt.Home.is_eq(i, h)), Be.Edit{h, o, p}, Tu.Edited(TO, r, i)) : Maybe<&2, Be.Edit<TO>>}:
  %O.home.by(i, h) : {Tu.Edited(TO, Be.Edits.if(TO, b, h, o, p, r), i) == Tu.Edited.if(TO, Bool.and(Edits.has(TO, b, o, p), _), Be.Edit{h, o, p}, Tu.Edited(TO, r, i)) : Maybe<&2, Be.Edit<TO>>}
  one.found(TO, b, o, p, h, r, i)

# whether the home i has an edit when it was looked at
def Has(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: R -> L, +c: H.Cx<R, TO, L>, +i: Nt.Home) -> Bool:
  Edits.has(TO, Co.Picked.has(H.Marks(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Be.Home.name(i)), Wk.Seen.obj(TO, Hm.Homes.get(Wk.Seen<TO>, i, H.Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))), Wk.Seen.obj(TO, Hm.Homes.get(Wk.Seen<TO>, i, H.Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))))

def rt.none.if(-TO: Data, b: Bool) -> F(Edits.has(TO, b, None{}, None{})):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def rt.none(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: R -> L, +c: H.Cx<R, TO, L>) -> F(Has(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c, Nt.Home.rt{})):
  rt.none.if(TO, Co.Picked.has(H.Marks(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Be.Home.name(Nt.Home.rt{})))

# The edit of each home
# ---------------------

def if.same(-TO: Data, a: Bool, b: Bool, -e: Be.Edit<TO>, -r: Maybe<&2, Be.Edit<TO>>) -> {Tu.Edited.if(TO, Bool.and(a, b), e, Tu.Edited.if(TO, Bool.and(b, True{}), e, r)) == Tu.Edited.if(TO, b, e, r) : Maybe<&2, Be.Edit<TO>>}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def if.other(-TO: Data, x: Bool, -e: Be.Edit<TO>, -r: Maybe<&2, Be.Edit<TO>>) -> {Tu.Edited.if(TO, Bool.and(x, False{}), e, r) == r : Maybe<&2, Be.Edit<TO>>}:
  match x:
    case True{}:
      {==}
    case False{}:
      {==}

# The edit for a changed home, from the previous object to the current one.
def Edit.of(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: R -> L, +c: H.Cx<R, TO, L>, +i: Nt.Home) -> Be.Edit<TO>:
  Be.Edit{i, Wk.Seen.obj(TO, Hm.Homes.get(Wk.Seen<TO>, i, H.Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))),
    Wk.Seen.obj(TO, Hm.Homes.get(Wk.Seen<TO>, i, H.Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)))}

# b: h is the home i
def edited.if(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: R -> L, b: Bool, +c: H.Cx<R, TO, L>, +h: Nt.Home, +i: Nt.Home, +rest: List<&2, Nt.Home>, +r: Edits(TO), +eb: {Nt.Home.is_eq(h, i) == b : Bool}) ->
  {Tu.Edited.if(TO, Bool.and(Be.Homes.are_in.by(~Nt.Home.is_eq, rest, i), Has(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c, i)), Edit.of(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c, i), Tu.Edited.if(TO, Bool.and(Has(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c, h), Nt.Home.is_eq(i, h)), Edit.of(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c, h), Tu.Edited(TO, r, i))) == Tu.Edited.if(TO, Bool.and(Bool.or(b, Be.Homes.are_in.by(~Nt.Home.is_eq, rest, i)), Has(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c, i)), Edit.of(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c, i), Tu.Edited(TO, r, i)) : Maybe<&2, Be.Edit<TO>>}:
  match b:
    case True{}:
      %Equal.sym(Nt.Home, h, i, Same.home.eq(h, i, eb)) :
        {Tu.Edited.if(TO, Bool.and(Be.Homes.are_in.by(~Nt.Home.is_eq, rest, i), Has(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c, i)), Edit.of(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c, i), Tu.Edited.if(TO, Bool.and(Has(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c, _), Nt.Home.is_eq(i, _)), Edit.of(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c, _), Tu.Edited(TO, r, i))) == Tu.Edited.if(TO, Has(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c, i), Edit.of(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c, i), Tu.Edited(TO, r, i)) : Maybe<&2, Be.Edit<TO>>}
      %Equal.sym(Bool, Nt.Home.is_eq(i, i), True{}, Same.home.refl(i)) :
        {Tu.Edited.if(TO, Bool.and(Be.Homes.are_in.by(~Nt.Home.is_eq, rest, i), Has(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c, i)), Edit.of(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c, i), Tu.Edited.if(TO, Bool.and(Has(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c, i), _), Edit.of(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c, i), Tu.Edited(TO, r, i))) == Tu.Edited.if(TO, Has(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c, i), Edit.of(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c, i), Tu.Edited(TO, r, i)) : Maybe<&2, Be.Edit<TO>>}
      if.same(TO, Be.Homes.are_in.by(~Nt.Home.is_eq, rest, i), Has(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c, i), Edit.of(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c, i), Tu.Edited(TO, r, i))
    case False{}:
      %Equal.sym(Bool, Nt.Home.is_eq(i, h), False{}, We.home.ne(h, i, Nt.Home.is_eq(i, h), {==}, eb)) :
        {Tu.Edited.if(TO, Bool.and(Be.Homes.are_in.by(~Nt.Home.is_eq, rest, i), Has(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c, i)), Edit.of(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c, i), Tu.Edited.if(TO, Bool.and(Has(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c, h), _), Edit.of(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c, h), Tu.Edited(TO, r, i))) == Tu.Edited.if(TO, Bool.and(Be.Homes.are_in.by(~Nt.Home.is_eq, rest, i), Has(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c, i)), Edit.of(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c, i), Tu.Edited(TO, r, i)) : Maybe<&2, Be.Edit<TO>>}
      Equal.cong(Maybe<&2, Be.Edit<TO>>, Maybe<&2, Be.Edit<TO>>, x => Tu.Edited.if(TO, Bool.and(Be.Homes.are_in.by(~Nt.Home.is_eq, rest, i), Has(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c, i)), Edit.of(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c, i), x), Tu.Edited.if(TO, Bool.and(Has(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c, h), False{}), Edit.of(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c, h), Tu.Edited(TO, r, i)), Tu.Edited(TO, r, i), if.other(TO, Has(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c, h), Edit.of(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c, h), Tu.Edited(TO, r, i)))

# FACT: a home that was looked at has its edit, or none when it did not change
def edited(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: R -> L, us: List<&2, Nt.Home>, +c: H.Cx<R, TO, L>, +r: Edits(TO), +i: Nt.Home) -> {Tu.Edited(TO, Be.Edits.of(~TO, ~Co.Picked, ~Co.Picked.has, us, H.Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), H.Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), H.Marks(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), r), i) == Tu.Edited.if(TO, Bool.and(Be.Homes.are_in.by(~Nt.Home.is_eq, us, i), Has(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c, i)), Edit.of(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c, i), Tu.Edited(TO, r, i)) : Maybe<&2, Be.Edit<TO>>}:
  match us:
    case Nil{}:
      {==}
    case Con{+h, +rest}:
      +r1 = Be.Edits.if(TO, Co.Picked.has(H.Marks(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Be.Home.name(h)), h, Wk.Seen.obj(TO, Hm.Homes.get(Wk.Seen<TO>, h, H.Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))), Wk.Seen.obj(TO, Hm.Homes.get(Wk.Seen<TO>, h, H.Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))), r)
      %Po.homes.or(h, rest, i) :
        {Tu.Edited(TO, Be.Edits.of(~TO, ~Co.Picked, ~Co.Picked.has, Con{h, rest}, H.Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), H.Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), H.Marks(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), r), i) == Tu.Edited.if(TO, Bool.and(_, Has(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c, i)), Edit.of(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c, i), Tu.Edited(TO, r, i)) : Maybe<&2, Be.Edit<TO>>}
      Equal.trans(Maybe<&2, Be.Edit<TO>>, Tu.Edited(TO, Be.Edits.of(~TO, ~Co.Picked, ~Co.Picked.has, rest, H.Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), H.Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), H.Marks(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), r1), i), Tu.Edited.if(TO, Bool.and(Be.Homes.are_in.by(~Nt.Home.is_eq, rest, i), Has(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c, i)), Edit.of(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c, i), Tu.Edited(TO, r1, i)), Tu.Edited.if(TO, Bool.and(Bool.or(Nt.Home.is_eq(h, i), Be.Homes.are_in.by(~Nt.Home.is_eq, rest, i)), Has(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c, i)), Edit.of(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c, i), Tu.Edited(TO, r, i)),
        edited(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, rest, c, r1, i),
        (%Equal.sym(Maybe<&2, Be.Edit<TO>>, Tu.Edited(TO, r1, i), Tu.Edited.if(TO, Bool.and(Has(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c, h), Nt.Home.is_eq(i, h)), Edit.of(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c, h), Tu.Edited(TO, r, i)), one.edited(TO, Co.Picked.has(H.Marks(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Be.Home.name(h)), Wk.Seen.obj(TO, Hm.Homes.get(Wk.Seen<TO>, h, H.Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))), Wk.Seen.obj(TO, Hm.Homes.get(Wk.Seen<TO>, h, H.Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))), h, r, i)) :
          {Tu.Edited.if(TO, Bool.and(Be.Homes.are_in.by(~Nt.Home.is_eq, rest, i), Has(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c, i)), Edit.of(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c, i), _) == Tu.Edited.if(TO, Bool.and(Bool.or(Nt.Home.is_eq(h, i), Be.Homes.are_in.by(~Nt.Home.is_eq, rest, i)), Has(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c, i)), Edit.of(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c, i), Tu.Edited(TO, r, i)) : Maybe<&2, Be.Edit<TO>>};
         edited.if(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, Nt.Home.is_eq(h, i), c, h, i, rest, r, {==})))

# Fair edits
# ----------

# no home of us has an edit in r
def Quiet(-TO: Data, us: List<&2, Nt.Home>, +r: Edits(TO)) -> Data:
  match us:
    case Nil{}:
      Unit
    case Con{+h, rest}:
      K.P2({Tu.Edited(TO, r, h) == None{} : Maybe<&2, Be.Edit<TO>>}, Quiet(TO, rest, r))

def quiet.none(-TO: Data, us: List<&2, Nt.Home>) -> Quiet(TO, us, Nil{}):
  match us:
    case Nil{}:
      Unit{}
    case Con{_, +rest}:
      ({==}, quiet.none(TO, rest))

def and.none(-TO: Data, a: Bool, b: Bool, -e: Be.Edit<TO>, -r: Maybe<&2, Be.Edit<TO>>, n: (T(a) -> T(b) -> Empty), q: {r == None{} : Maybe<&2, Be.Edit<TO>>}) -> {Tu.Edited.if(TO, Bool.and(a, b), e, r) == None{} : Maybe<&2, Be.Edit<TO>>}:
  match a b:
    case True{} True{}:
      Empty.absurd({Tu.Edited.if(TO, True{}, e, r) == None{} : Maybe<&2, Be.Edit<TO>>}, n({==})({==}))
    case True{} False{}:
      q
    case False{} True{}:
      q
    case False{} False{}:
      q

# a home that is a def is there once, and the runtime has no edit
def twice(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: R -> L, h: Nt.Home, +c: H.Cx<R, TO, L>, +rest: List<&2, Nt.Home>, once: F(Bool.and(Tu.Home.is_def(h), Be.Homes.are_in.by(~Nt.Home.is_eq, rest, h))), has: T(Has(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c, h)), in: T(Be.Homes.are_in.by(~Nt.Home.is_eq, rest, h))) -> Empty:
  match h:
    case Nt.Home.def{+s, +k}:
      Pl.not.both(Be.Homes.are_in.by(~Nt.Home.is_eq, rest, Nt.Home.def{s, k}), in, once, Empty)
    case Nt.Home.rt{}:
      Pl.not.both(Has(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c, Nt.Home.rt{}), has, rt.none(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Empty)

# the homes js of the list us, after the edit of the home h, which is not in it again
def quiet.more(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: R -> L, js: List<&2, Nt.Home>, +us: List<&2, Nt.Home>, +c: H.Cx<R, TO, L>, +h: Nt.Home, +r: Edits(TO), +once: F(Bool.and(Tu.Home.is_def(h), Be.Homes.are_in.by(~Nt.Home.is_eq, us, h))), s: H.Sub(js, us), q: Quiet(TO, js, r)) -> Quiet(TO, js, Be.Edits.if(TO, Co.Picked.has(H.Marks(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Be.Home.name(h)), h, Wk.Seen.obj(TO, Hm.Homes.get(Wk.Seen<TO>, h, H.Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))), Wk.Seen.obj(TO, Hm.Homes.get(Wk.Seen<TO>, h, H.Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))), r)):
  match js:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      (a, b) = s
      (x, y) = q
      ((%Equal.sym(Maybe<&2, Be.Edit<TO>>, Tu.Edited(TO, Be.Edits.if(TO, Co.Picked.has(H.Marks(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Be.Home.name(h)), h, Wk.Seen.obj(TO, Hm.Homes.get(Wk.Seen<TO>, h, H.Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))), Wk.Seen.obj(TO, Hm.Homes.get(Wk.Seen<TO>, h, H.Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))), r), j), Tu.Edited.if(TO, Bool.and(Has(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c, h), Nt.Home.is_eq(j, h)), Edit.of(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c, h), Tu.Edited(TO, r, j)), one.edited(TO, Co.Picked.has(H.Marks(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Be.Home.name(h)), Wk.Seen.obj(TO, Hm.Homes.get(Wk.Seen<TO>, h, H.Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))), Wk.Seen.obj(TO, Hm.Homes.get(Wk.Seen<TO>, h, H.Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))), h, r, j)) : {_ == None{} : Maybe<&2, Be.Edit<TO>>};
        and.none(TO, Has(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c, h), Nt.Home.is_eq(j, h), Edit.of(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c, h), Tu.Edited(TO, r, j), u => v => twice(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, h, c, us, once, u, (%Same.home.eq(j, h, v) : T(Be.Homes.are_in.by(~Nt.Home.is_eq, us, _)); a)), x)), quiet.more(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, rest, us, c, h, r, once, b, y))

def fair.if(-TO: Data, b: Bool, o: Maybe<&2, TO>, p: Maybe<&2, TO>, +h: Nt.Home, +r: Edits(TO), -g: G.Reg(TO), d: (T(Edits.has(TO, b, o, p)) -> T(Tu.Home.is_def(h))), e: {G.Get(TO, g, h) == o : Maybe<&2, TO>}, q: {Tu.Edited(TO, r, h) == None{} : Maybe<&2, Be.Edit<TO>>}, f: Tu.Fair(TO, r, g)) -> Tu.Fair(TO, Be.Edits.if(TO, b, h, o, p, r), g):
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

def has.def(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: R -> L, h: Nt.Home, +c: H.Cx<R, TO, L>, e: T(Has(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c, h))) -> T(Tu.Home.is_def(h)):
  match h:
    case Nt.Home.def{_, _}:
      {==}
    case Nt.Home.rt{}:
      Pl.not.both(Has(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c, Nt.Home.rt{}), e, rt.none(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), T(False{}))

def fair.of(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: R -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, us: List<&2, Nt.Home>, +c: H.Cx<R, TO, L>, +g: H.Given(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c), +r: Edits(TO), once: Pl.Once(us), q: Quiet(TO, us, r), +f: Tu.Fair(TO, r, H.Reg(R, TO, L, c))) -> Tu.Fair(TO, Be.Edits.of(~TO, ~Co.Picked, ~Co.Picked.has, us, H.Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), H.Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), H.Marks(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), r), H.Reg(R, TO, L, c)):
  match us:
    case Nil{}:
      f
    case Con{+h, +rest}:
      (+o1, o2) = once
      (q1, q2) = q
      fair.of(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, rest, c, g, Be.Edits.if(TO, Co.Picked.has(H.Marks(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Be.Home.name(h)), h, Wk.Seen.obj(TO, Hm.Homes.get(Wk.Seen<TO>, h, H.Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))), Wk.Seen.obj(TO, Hm.Homes.get(Wk.Seen<TO>, h, H.Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))), r), o2, quiet.more(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, rest, rest, c, h, r, o1, H.sub.refl(rest), q2), fair.if(TO, Co.Picked.has(H.Marks(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Be.Home.name(h)), Wk.Seen.obj(TO, Hm.Homes.get(Wk.Seen<TO>, h, H.Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))), Wk.Seen.obj(TO, Hm.Homes.get(Wk.Seen<TO>, h, H.Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))), h, r, H.Reg(R, TO, L, c), x => has.def(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, h, c, x), Equal.sym(Maybe<&2, TO>, Wk.Seen.obj(TO, Hm.Homes.get(Wk.Seen<TO>, h, H.Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))), G.Get(TO, H.Reg(R, TO, L, c), h), H.was(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c, h, g)), q1, f))

# the edits of the compile
def Es(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: R -> L, +c: H.Cx<R, TO, L>) -> Edits(TO):
  Be.Edits.of(~TO, ~Co.Picked, ~Co.Picked.has, H.Us(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), H.Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), H.Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), H.Marks(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Nil{})

# FACT: each home that has an edit has one, with the object that it had
def fair(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: R -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, +c: H.Cx<R, TO, L>, +g: H.Given(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c)) -> Tu.Fair(TO, Es(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), H.Reg(R, TO, L, c)):
  fair.of(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, H.Us(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), c, g, Nil{}, Pl.once.is(Be.Names.homes(Co.Picked.names(H.Marks(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), H.Js(R, TO, L, c)), Hm.Homes.none(Unit)), quiet.none(TO, H.Us(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), Unit{})

# The new program
# ---------------

def Prog(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: R -> L, +c: H.Cx<R, TO, L>) -> G.Reg(TO):
  G.Reg.edits(TO, Es(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), H.Reg(R, TO, L, c))

def turns.is(-R: Data, -TO: Data, ts: Tn.Turns(R, TO)) -> G.Is(TO, Tn.Turns.homes(R, TO, ts)):
  match ts:
    case Nil{}:
      Unit{}
    case Con{+t, +rest}:
      G.edits.is(TO, Tn.Turn.edits(R, TO, t), Tn.Turns.homes(R, TO, rest), turns.is(R, TO, rest))

def old.is(-R: Data, -TO: Data, -L: Data, +c: H.Cx<R, TO, L>) -> G.Is(TO, H.Reg(R, TO, L, c)):
  turns.is(R, TO, Con{H.One(R, TO, L, c), H.Rest(R, TO, L, c)})

def prog.is(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: R -> L, +c: H.Cx<R, TO, L>) -> G.Is(TO, Prog(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)):
  G.edits.is(TO, Es(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), H.Reg(R, TO, L, c), old.is(R, TO, L, c))

# a home that has no edit is as it was
def same.if(-TO: Data, b: Bool, o: Maybe<&2, TO>, p: Maybe<&2, TO>, e: F(Edits.has(TO, b, o, p)), eq: (F(b) -> T(Maybe.is_some(&2, TO, o)) -> T(Maybe.is_some(&2, TO, p)) -> {o == p : Maybe<&2, TO>})) -> {o == p : Maybe<&2, TO>}:
  match b o p:
    case False{} Some{_} Some{_}:
      eq({==})({==})({==})
    case False{} Some{+x} None{}:
      K.ft({Some{x} == None{} : Maybe<&2, TO>}, e)
    case False{} None{} Some{+y}:
      K.ft({None{} == Some{y} : Maybe<&2, TO>}, e)
    case False{} None{} None{}:
      {==}
    case True{} Some{+x} Some{+y}:
      K.ft({Some{x} == Some{y} : Maybe<&2, TO>}, e)
    case True{} Some{+x} None{}:
      K.ft({Some{x} == None{} : Maybe<&2, TO>}, e)
    case True{} None{} Some{+y}:
      K.ft({None{} == Some{y} : Maybe<&2, TO>}, e)
    case True{} None{} None{}:
      {==}

# without a mark the engine has the same object, before and now
def same.object(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: R -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, m: Maybe<&2, Wk.Seen<TO>>, l: Maybe<&2, Wk.Seen<TO>>, +c: H.Cx<R, TO, L>, +g: H.Given(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c), +i: Nt.Home, +em: {Hm.Homes.get(Wk.Seen<TO>, i, H.Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)) == m : Maybe<&2, Wk.Seen<TO>>}, +el: {Hm.Homes.get(Wk.Seen<TO>, i, H.Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)) == l : Maybe<&2, Wk.Seen<TO>>}, n: F(Co.Picked.has(H.Marks(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Be.Home.name(i))), a: T(Maybe.is_some(&2, TO, Wk.Seen.obj(TO, m))), b: T(Maybe.is_some(&2, TO, Wk.Seen.obj(TO, l)))) -> {Wk.Seen.obj(TO, m) == Wk.Seen.obj(TO, l) : Maybe<&2, TO>}:
  match m l:
    case Some{Wk.Seen{+o, +r, +p}} Some{Wk.Seen{+q, +r2, +p2}}:
      +x = {H.object.asks(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, H.Asks(R, TO, L, c), H.Seed(R, TO, L, c), H.Ops(R, TO, L, c), i, o, H.quiet.object(~R, ~TO, ~L, ~hom, i, o, H.Last(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), H.Old(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), H.stays.quiet(~R, ~TO, ~L, ~hom, ~nam, i, o, H.Last(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), H.Old(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), n, H.was.stays(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c, i, g, Wk.Seen{o, r, p}, o, em, {==})))) : {Co.Engine.object(R, TO, L, i, H.New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)) == Some{o} : Maybe<&2, TO>}}
      Equal.trans(Maybe<&2, TO>, Some{o}, Co.Engine.object(R, TO, L, i, H.New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), Some{q}, Equal.sym(Maybe<&2, TO>, Co.Engine.object(R, TO, L, i, H.New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), Some{o}, x), H.object(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c, i, g, Wk.Seen{q, r2, p2}, q, el, {==}))
    case Some{Wk.Seen{+o, _, _}} None{}:
      K.ff({Some{o} == None{} : Maybe<&2, TO>}, b)
    case None{} +l0:
      K.ff({None{} == Wk.Seen.obj(TO, l0) : Maybe<&2, TO>}, a)

def same.out(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: R -> L, i: Nt.Home, +c: H.Cx<R, TO, L>, e: F(Be.Homes.are_in.by(~Nt.Home.is_eq, H.Us(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), i))) -> {Wk.Seen.obj(TO, Hm.Homes.get(Wk.Seen<TO>, i, H.Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))) == Wk.Seen.obj(TO, Hm.Homes.get(Wk.Seen<TO>, i, H.Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))) : Maybe<&2, TO>}:
  match i:
    case Nt.Home.rt{}:
      {==}
    case Nt.Home.def{+s, +k}:
      +j = {Nt.Home.def{s, k} : Nt.Home}
      Equal.cong(Maybe<&2, Wk.Seen<TO>>, Maybe<&2, TO>, m => Wk.Seen.obj(TO, m), Hm.Homes.get(Wk.Seen<TO>, j, H.Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), Hm.Homes.get(Wk.Seen<TO>, j, H.Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), Equal.sym(Maybe<&2, Wk.Seen<TO>>, Hm.Homes.get(Wk.Seen<TO>, j, H.Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), Hm.Homes.get(Wk.Seen<TO>, j, H.Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), H.new.out(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c, j, {==}, e)))

def same(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: R -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, b: Bool, +c: H.Cx<R, TO, L>, +g: H.Given(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c), +i: Nt.Home, eb: {Be.Homes.are_in.by(~Nt.Home.is_eq, H.Us(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), i) == b : Bool}, n: F(Bool.and(b, Has(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c, i)))) -> {Wk.Seen.obj(TO, Hm.Homes.get(Wk.Seen<TO>, i, H.Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))) == Wk.Seen.obj(TO, Hm.Homes.get(Wk.Seen<TO>, i, H.Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))) : Maybe<&2, TO>}:
  match b:
    case True{}:
      same.if(TO, Co.Picked.has(H.Marks(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Be.Home.name(i)), Wk.Seen.obj(TO, Hm.Homes.get(Wk.Seen<TO>, i, H.Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))), Wk.Seen.obj(TO, Hm.Homes.get(Wk.Seen<TO>, i, H.Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))), n, x => y => z => same.object(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, Hm.Homes.get(Wk.Seen<TO>, i, H.Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), Hm.Homes.get(Wk.Seen<TO>, i, H.Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), c, g, i, {==}, {==}, x, y, z))
    case False{}:
      same.out(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, i, c, eb)

# b: whether the home i has an edit
def reg.if(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: R -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, b: Bool, +c: H.Cx<R, TO, L>, +g: H.Given(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c), +i: Nt.Home, eb: {Bool.and(Be.Homes.are_in.by(~Nt.Home.is_eq, H.Us(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), i), Has(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c, i)) == b : Bool}, s: Tu.Said(TO, G.After(TO, Es(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), i, G.Get(TO, H.Reg(R, TO, L, c), i)), G.Get(TO, H.Reg(R, TO, L, c), i), Tu.Edited.if(TO, b, Be.Edit{i, Wk.Seen.obj(TO, Hm.Homes.get(Wk.Seen<TO>, i, H.Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))), Wk.Seen.obj(TO, Hm.Homes.get(Wk.Seen<TO>, i, H.Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)))}, None{}))) -> {G.After(TO, Es(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), i, G.Get(TO, H.Reg(R, TO, L, c), i)) == Wk.Seen.obj(TO, Hm.Homes.get(Wk.Seen<TO>, i, H.Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))) : Maybe<&2, TO>}:
  match b s:
    case True{} a:
      a
    case False{} a:
      Equal.trans(Maybe<&2, TO>, G.After(TO, Es(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), i, G.Get(TO, H.Reg(R, TO, L, c), i)), G.Get(TO, H.Reg(R, TO, L, c), i), Wk.Seen.obj(TO, Hm.Homes.get(Wk.Seen<TO>, i, H.Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))), a, Equal.trans(Maybe<&2, TO>, G.Get(TO, H.Reg(R, TO, L, c), i), Wk.Seen.obj(TO, Hm.Homes.get(Wk.Seen<TO>, i, H.Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))), Wk.Seen.obj(TO, Hm.Homes.get(Wk.Seen<TO>, i, H.Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))), Equal.sym(Maybe<&2, TO>, Wk.Seen.obj(TO, Hm.Homes.get(Wk.Seen<TO>, i, H.Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))), G.Get(TO, H.Reg(R, TO, L, c), i), H.was(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c, i, g)), same(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, Be.Homes.are_in.by(~Nt.Home.is_eq, H.Us(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), i), c, g, i, {==}, eb)))

# FACT: the new program has the objects of the new table
def reg(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: R -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, +c: H.Cx<R, TO, L>, +g: H.Given(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c), +i: Nt.Home) -> {G.Get(TO, Prog(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), i) == Wk.Seen.obj(TO, Hm.Homes.get(Wk.Seen<TO>, i, H.Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))) : Maybe<&2, TO>}:
  Equal.trans(Maybe<&2, TO>, G.Get(TO, Prog(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), i), G.After(TO, Es(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), i, G.Get(TO, H.Reg(R, TO, L, c), i)), Wk.Seen.obj(TO, Hm.Homes.get(Wk.Seen<TO>, i, H.Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))), G.edits.get(TO, Es(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), H.Reg(R, TO, L, c), i, old.is(R, TO, L, c)),
    reg.if(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, Bool.and(Be.Homes.are_in.by(~Nt.Home.is_eq, H.Us(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), i), Has(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c, i)), c, g, i, {==}, (%edited(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, H.Us(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), c, Nil{}, i) : Tu.Said(TO, G.After(TO, Es(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), i, G.Get(TO, H.Reg(R, TO, L, c), i)), G.Get(TO, H.Reg(R, TO, L, c), i), _); Tu.said(TO, Es(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), H.Reg(R, TO, L, c), i, G.Get(TO, H.Reg(R, TO, L, c), i), fair(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c, g)))))

# One home of it
# --------------

def One(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~emp: R -> L, +c: H.Cx<R, TO, L>, +i: Nt.Home, +o: TO) -> Data:
  K.P2({H.Obj(~lim, ~R, ~TO, ~L, ~mk, c, i) == Some{o} : Maybe<&2, TO>}, K.P2({Wk.Seen.obj(TO, Hm.Homes.get(Wk.Seen<TO>, i, H.Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))) == Some{o} : Maybe<&2, TO>}, K.P2(T(Co.Seen.is_held(~TO, ~nam, ~Nt.Home.is_eq, Hm.Homes.get(Wk.Seen<TO>, i, H.Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), i, H.Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), H.Ss(R, TO, L, c))), K.P2(T(Co.Homes.are_there(TO, hom(o), H.Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Co.Engine.defs(R, TO, L, H.New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)))), {Co.Engine.object(R, TO, L, i, H.New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)) == Some{o} : Maybe<&2, TO>}))))

def Found(-TO: Data, m: Maybe<&2, Wk.Seen<TO>>, +o: TO) -> Data:
  Sigma<&2, &2, Nat, r => Sigma<&2, &2, Maybe<&2, Nt.Home>, p => {m == Some{Wk.Seen{o, r, p}} : Maybe<&2, Wk.Seen<TO>>}>>

def found(-TO: Data, m: Maybe<&2, Wk.Seen<TO>>, +o: TO, e: {Wk.Seen.obj(TO, m) == Some{o} : Maybe<&2, TO>}) -> Found(TO, m, o):
  match m:
    case Some{Wk.Seen{+q, +r, +p}}:
      (r, (p, Equal.cong(TO, Maybe<&2, Wk.Seen<TO>>, x => Some{Wk.Seen{x, r, p}}, q, o, K.some.inj(TO, q, o, e))))
    case None{}:
      K.none.some(TO, Found(TO, None{}, o), o, e)

def one.of(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: R -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, ~namin: @o: TO -> @h: Nt.Home -> {nam(o, h) == True{} : Bool} -> {Be.Homes.are_in.by(~Nt.Home.is_eq, hom(o), h) == True{} : Bool}, ~hdefs: @o: TO -> Ow.All.defs(hom(o)), ~namof: @+fs: List<&2, Nt.Fun> -> @+h: Nt.Home -> {Be.Homes.are_in.by(~Nt.Home.is_eq, hom(mk(fs)), h) == True{} : Bool} -> {nam(mk(fs), h) == True{} : Bool}, +c: H.Cx<R, TO, L>, +g: H.Given(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c), +i: Nt.Home, +o: TO, e: {Wk.Seen.obj(TO, Hm.Homes.get(Wk.Seen<TO>, i, H.Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))) == Some{o} : Maybe<&2, TO>}, f: Found(TO, Hm.Homes.get(Wk.Seen<TO>, i, H.Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), o)) -> One(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~nam, ~emp, c, i, o):
  match f:
    case Tuple{+r, Tuple{+p, +q}}:
      +ob = {H.object(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c, i, g, Wk.Seen{o, r, p}, o, q, {==}) : {Co.Engine.object(R, TO, L, i, H.New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)) == Some{o} : Maybe<&2, TO>}}
      (H.compiled(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c, i, g, o, ob), (e, (H.held(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, ~namin, c, i, g, o, r, p, q), (H.there(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, ~hdefs, ~namof, c, i, g, o, r, p, q), ob))))

def one(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: R -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, ~namin: @o: TO -> @h: Nt.Home -> {nam(o, h) == True{} : Bool} -> {Be.Homes.are_in.by(~Nt.Home.is_eq, hom(o), h) == True{} : Bool}, ~hdefs: @o: TO -> Ow.All.defs(hom(o)), ~namof: @+fs: List<&2, Nt.Fun> -> @+h: Nt.Home -> {Be.Homes.are_in.by(~Nt.Home.is_eq, hom(mk(fs)), h) == True{} : Bool} -> {nam(mk(fs), h) == True{} : Bool}, +c: H.Cx<R, TO, L>, +g: H.Given(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c), +i: Nt.Home, +o: TO, e: {G.Get(TO, Prog(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), i) == Some{o} : Maybe<&2, TO>}) -> One(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~nam, ~emp, c, i, o):
  +s = {Equal.trans(Maybe<&2, TO>, Wk.Seen.obj(TO, Hm.Homes.get(Wk.Seen<TO>, i, H.Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))), G.Get(TO, Prog(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), i), Some{o}, Equal.sym(Maybe<&2, TO>, G.Get(TO, Prog(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), i), Wk.Seen.obj(TO, Hm.Homes.get(Wk.Seen<TO>, i, H.Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))), reg(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c, g, i)), e) : {Wk.Seen.obj(TO, Hm.Homes.get(Wk.Seen<TO>, i, H.Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))) == Some{o} : Maybe<&2, TO>}}
  one.of(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, ~namin, ~hdefs, ~namof, c, g, i, o, s, found(TO, Hm.Homes.get(Wk.Seen<TO>, i, H.Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), o, s))

def one.made(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~emp: R -> L, -c: H.Cx<R, TO, L>, -i: Nt.Home, -o: TO, x: One(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~nam, ~emp, c, i, o)) -> {H.Obj(~lim, ~R, ~TO, ~L, ~mk, c, i) == Some{o} : Maybe<&2, TO>}:
  (a, _) = x
  a

def one.seen(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~emp: R -> L, -c: H.Cx<R, TO, L>, -i: Nt.Home, -o: TO, x: One(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~nam, ~emp, c, i, o)) -> {Wk.Seen.obj(TO, Hm.Homes.get(Wk.Seen<TO>, i, H.Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))) == Some{o} : Maybe<&2, TO>}:
  (_, (a, _)) = x
  a

def one.held(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~emp: R -> L, -c: H.Cx<R, TO, L>, -i: Nt.Home, -o: TO, x: One(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~nam, ~emp, c, i, o)) -> T(Co.Seen.is_held(~TO, ~nam, ~Nt.Home.is_eq, Hm.Homes.get(Wk.Seen<TO>, i, H.Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), i, H.Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), H.Ss(R, TO, L, c))):
  (_, (_, (a, _))) = x
  a

def one.there(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~emp: R -> L, -c: H.Cx<R, TO, L>, -i: Nt.Home, -o: TO, x: One(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~nam, ~emp, c, i, o)) -> T(Co.Homes.are_there(TO, hom(o), H.Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Co.Engine.defs(R, TO, L, H.New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)))):
  (_, (_, (_, (a, _)))) = x
  a

def one.object(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~emp: R -> L, -c: H.Cx<R, TO, L>, -i: Nt.Home, -o: TO, x: One(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~nam, ~emp, c, i, o)) -> {Co.Engine.object(R, TO, L, i, H.New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)) == Some{o} : Maybe<&2, TO>}:
  (_, (_, (_, (_, a)))) = x
  a

# It misses no home
# -----------------

def obj.some(-TO: Data, m: Maybe<&2, Wk.Seen<TO>>, e: T(Maybe.is_some(&2, Wk.Seen<TO>, m))) -> T(Maybe.is_some(&2, TO, Wk.Seen.obj(TO, m))):
  match m:
    case Some{Wk.Seen{_, _, _}}:
      {==}
    case None{}:
      e

def prog.has(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: R -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, +c: H.Cx<R, TO, L>, +g: H.Given(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c), +j: Nt.Home, e: T(Wk.Homes.has(Wk.Seen<TO>, j, H.Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)))) -> T(Po.Prog(TO, Prog(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), j)):
  %Equal.sym(Maybe<&2, TO>, G.Get(TO, Prog(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), j), Wk.Seen.obj(TO, Hm.Homes.get(Wk.Seen<TO>, j, H.Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))), reg(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c, g, j)) : T(Maybe.is_some(&2, TO, _))
  obj.some(TO, Hm.Homes.get(Wk.Seen<TO>, j, H.Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), e)

def prog.if(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: R -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, b: Bool, +c: H.Cx<R, TO, L>, +g: H.Given(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c), +j: Nt.Home, +eb: {Po.Prog(TO, Prog(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), j) == b : Bool}, a: T(Pl.Fits(TO, j, H.Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Co.Engine.defs(R, TO, L, H.New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))))) -> La.Unless(b, {H.Obj(~lim, ~R, ~TO, ~L, ~mk, c, j) == None{} : Maybe<&2, TO>}):
  match b:
    case True{}:
      Unit{}
    case False{}:
      Pn.or.case(Wk.Homes.has(Wk.Seen<TO>, j, H.Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), Be.Home.is_free(j, Co.Engine.defs(R, TO, L, H.New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))), {H.Obj(~lim, ~R, ~TO, ~L, ~mk, c, j) == None{} : Maybe<&2, TO>}, a, x => Pl.not.both(Po.Prog(TO, Prog(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), j), prog.has(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c, g, j, x), eb, {H.Obj(~lim, ~R, ~TO, ~L, ~mk, c, j) == None{} : Maybe<&2, TO>}), x => H.free.none(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c, j, g, x))

def there(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: R -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, js: List<&2, Nt.Home>, +c: H.Cx<R, TO, L>, +g: H.Given(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c), +a: T(Co.Homes.are_there(TO, js, H.Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Co.Engine.defs(R, TO, L, H.New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))))) -> La.There(~lim, ~TO, ~mk, js, Prog(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Op.Seed.fuel(R, H.Seed(R, TO, L, c)), H.Ds(R, TO, L, c)):
  match js:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      +f = Pl.Fits(TO, j, H.Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Co.Engine.defs(R, TO, L, H.New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)))
      (prog.if(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, Po.Prog(TO, Prog(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), j), c, g, j, {==}, K.and.l(f, Co.Homes.are_there(TO, rest, H.Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Co.Engine.defs(R, TO, L, H.New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))), a)), there(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, rest, c, g, K.and.r(f, Co.Homes.are_there(TO, rest, H.Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Co.Engine.defs(R, TO, L, H.New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))), a)))

def only.if(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: R -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, b: Bool, +s: Nt.Side, +k: List<&2, Word(8n)>, +hs: Hm.Homes<Wk.Seen<TO>>, +c: H.Cx<R, TO, L>, +g: H.Given(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c), e: {H.Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c) == hs : Hm.Homes<Wk.Seen<TO>>}, eb: {Wk.Homes.has(Wk.Seen<TO>, Nt.Home.def{s, k}, hs) == b : Bool}) -> La.Unless(Bool.not(b), T(Po.Prog(TO, Prog(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Nt.Home.def{s, k}))):
  match b:
    case True{}:
      prog.has(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c, g, Nt.Home.def{s, k}, (%Equal.sym(Hm.Homes<Wk.Seen<TO>>, H.Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), hs, e) : T(Wk.Homes.has(Wk.Seen<TO>, Nt.Home.def{s, k}, _)); eb))
    case False{}:
      Unit{}

def only(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: R -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, t: Nm.Trie<Wk.Seen<TO>>, +s: Nt.Side, +hs: Hm.Homes<Wk.Seen<TO>>, +c: H.Cx<R, TO, L>, +g: H.Given(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c), +e: {H.Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c) == hs : Hm.Homes<Wk.Seen<TO>>}) -> La.Only(TO, t, s, hs, Prog(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)):
  match t:
    case Nm.Trie.empty{}:
      Unit{}
    case Nm.Trie.node{_, +k, _, +lo, +hi}:
      (only.if(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, Wk.Homes.has(Wk.Seen<TO>, Nt.Home.def{s, k}, hs), s, k, hs, c, g, e, {==}), (only(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, lo, s, hs, c, g, e), only(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, hi, s, hs, c, g, e)))

def table(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: R -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, hs: Hm.Homes<Wk.Seen<TO>>, +c: H.Cx<R, TO, L>, +g: H.Given(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c), +e: {H.Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c) == hs : Hm.Homes<Wk.Seen<TO>>}) -> La.Table(TO, hs, Prog(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)):
  match hs:
    case Hm.Homes{+cs, +vs, +ts}:
      +all = {Hm.Homes{cs, vs, ts} : Hm.Homes<Wk.Seen<TO>>}
      (only(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, cs, Nt.Side.call{}, all, c, g, e), (only(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, vs, Nt.Side.value{}, all, c, g, e), only(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, ts, Nt.Side.tree{}, all, c, g, e)))

# All homes
# ---------

def alls(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: R -> L, +c: H.Cx<R, TO, L>) -> S.All(Nb.Part, Prog(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), x => G.Has(TO, Prog(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), x)):
  G.self.all(TO, Prog(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), prog.is(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))

def reached(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: R -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, ~namin: @o: TO -> @h: Nt.Home -> {nam(o, h) == True{} : Bool} -> {Be.Homes.are_in.by(~Nt.Home.is_eq, hom(o), h) == True{} : Bool}, ~hdefs: @o: TO -> Ow.All.defs(hom(o)), ~namof: @+fs: List<&2, Nt.Fun> -> @+h: Nt.Home -> {Be.Homes.are_in.by(~Nt.Home.is_eq, hom(mk(fs)), h) == True{} : Bool} -> {nam(mk(fs), h) == True{} : Bool}, gs: G.Reg(TO), +c: H.Cx<R, TO, L>, +g: H.Given(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c), h: S.All(Nb.Part, gs, x => G.Has(TO, Prog(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), x))) -> La.Reached(~lim, ~TO, ~mk, ~hom, ~nam, gs, Prog(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), H.Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), H.Ss(R, TO, L, c), Op.Seed.fuel(R, H.Seed(R, TO, L, c)), H.Ds(R, TO, L, c)):
  match gs:
    case Nil{}:
      Unit{}
    case Con{Pt.Part{+i, +o}, +rest}:
      (a, b) = h
      +x = {one(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, ~namin, ~hdefs, ~namof, c, g, i, o, G.has.get(TO, Prog(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), i, o, a)) : One(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~nam, ~emp, c, i, o)}
      (one.made(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~nam, ~emp, c, i, o, x), (one.seen(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~nam, ~emp, c, i, o, x), (one.held(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~nam, ~emp, c, i, o, x), (there(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, hom(o), c, g, one.there(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~nam, ~emp, c, i, o, x)), reached(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, ~namin, ~hdefs, ~namof, rest, c, g, b)))))

def stay(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: R -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, ~namin: @o: TO -> @h: Nt.Home -> {nam(o, h) == True{} : Bool} -> {Be.Homes.are_in.by(~Nt.Home.is_eq, hom(o), h) == True{} : Bool}, ~hdefs: @o: TO -> Ow.All.defs(hom(o)), ~namof: @+fs: List<&2, Nt.Fun> -> @+h: Nt.Home -> {Be.Homes.are_in.by(~Nt.Home.is_eq, hom(mk(fs)), h) == True{} : Bool} -> {nam(mk(fs), h) == True{} : Bool}, gs: G.Reg(TO), +c: H.Cx<R, TO, L>, +g: H.Given(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c), +l: L, +k: Nat, +os: List<&2, Nt.Home>, h: S.All(Nb.Part, gs, x => G.Has(TO, Prog(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), x))) -> La.Stay(~R, ~TO, ~L, ~hom, ~nam, gs, Co.Last{l, H.Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), k, H.Ss(R, TO, L, c), os, Co.Picked.empty()}, H.New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)):
  match gs:
    case Nil{}:
      Unit{}
    case Con{Pt.Part{+i, +o}, +rest}:
      (a, b) = h
      +x = {one(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, ~namin, ~hdefs, ~namof, c, g, i, o, G.has.get(TO, Prog(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), i, o, a)) : One(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~nam, ~emp, c, i, o)}
      ((one.seen(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~nam, ~emp, c, i, o, x), (one.held(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~nam, ~emp, c, i, o, x), (one.object(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~nam, ~emp, c, i, o, x), one.there(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~nam, ~emp, c, i, o, x)))), stay(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, ~namin, ~hdefs, ~namof, rest, c, g, l, k, os, b))

# The law
# -------

def tested(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: R -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, ~namin: @o: TO -> @h: Nt.Home -> {nam(o, h) == True{} : Bool} -> {Be.Homes.are_in.by(~Nt.Home.is_eq, hom(o), h) == True{} : Bool}, ~hdefs: @o: TO -> Ow.All.defs(hom(o)), ~namof: @+fs: List<&2, Nt.Fun> -> @+h: Nt.Home -> {Be.Homes.are_in.by(~Nt.Home.is_eq, hom(mk(fs)), h) == True{} : Bool} -> {nam(mk(fs), h) == True{} : Bool}, +c: H.Cx<R, TO, L>, +g: H.Given(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c), +l: L, +k: Nat, +os: List<&2, Nt.Home>) -> K.P2(Tu.Fair(TO, Es(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), H.Reg(R, TO, L, c)), K.P2(La.Program(~lim, ~TO, ~mk, ~hom, ~nam, Prog(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), H.Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), H.Ss(R, TO, L, c), Op.Seed.fuel(R, H.Seed(R, TO, L, c)), H.Ds(R, TO, L, c)), La.Stay(~R, ~TO, ~L, ~hom, ~nam, Prog(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Co.Last{l, H.Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), k, H.Ss(R, TO, L, c), os, Co.Picked.empty()}, H.New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)))):
  (fair(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c, g), ((prog.is(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), (table(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, H.Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), c, g, {==}), (there(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, H.Ss(R, TO, L, c), c, g, H.starts.there(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c, g)), reached(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, ~namin, ~hdefs, ~namof, Prog(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), c, g, alls(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))))), stay(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, ~namin, ~hdefs, ~namof, Prog(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), c, g, l, k, os, alls(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))))

# the turns of the law are those of c. This stands alone: the kernel in Lean compares the programs
# of two turns as they are written, or goes through the linker
def turns.cx(-R: Data, -TO: Data, -L: Data, +n: Op.Seed<R>, +h: Op.Ops(TO, L), +ds: List<&2, Bk.Def>, +t: Tn.Turn(R, TO), +ts: Tn.Turns(R, TO), +as: List<&2, Nt.Home>, +js: List<&2, Nt.Home>, +ps: Hm.Homes<Wk.Seen<TO>>, +ss: List<&2, Nt.Home>) ->
  {Con{t, ts} == Con{H.One(R, TO, L, H.Cx{n, h, ds, t, ts, as, js, ps, ss}), H.Rest(R, TO, L, H.Cx{n, h, ds, t, ts, as, js, ps, ss})} : Tn.Turns(R, TO)}:
  {==}

# LAW: whatever the search proposes, it is the program when it passes the test
def La.a_tested_program(lim, R, TO, L, P, mk, hom, nam, sth, str, emp, lnk, namin, hdefs, namof, n, h, ds, same, t, ts, kept, as, js, ps, ss, fine, l, k, os):
  tested(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, ~namin, ~hdefs, ~namof, H.Cx{n, h, ds, t, ts, as, js, ps, ss}, (same, ((%turns.cx(R, TO, L, n, h, ds, t, ts, as, js, ps, ss) : La.Kept(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, n, h, _); kept), fine)), l, k, os)
