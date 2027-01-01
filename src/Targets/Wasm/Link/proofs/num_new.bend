# Link: the program of some homes
# ===============================
#
# Homes that are new, each of them once: their edits are edits of the empty program
# (fair), they are found in it (get), and the pages of the program are theirs (paged).

import Base
import ../../../../Shared/proofs/word.bend as Wo
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../impl.bend as Lk
import ../numbers.bend as Nb
import ../../../shared/proofs/home_order.bend as O
import ../../../shared/proofs/label_sorted.bend as S
import ../../../shared/proofs/registry.bend as G
import ./num_edit.bend as E
import ./num_hash.bend as Hs
import ./num_state.bend as St
import ./num_made.bend as Mk
import ./num_step.bend as Sp
import ./num_first.bend as Fi
import ../../../shared/parts.bend as Pt
import ../../../shared/backend.bend as Be
import ../../../shared/homes.bend as Hm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../shared/proofs/turns.bend as Tu

def Parts() -> Data:
  List<&2, Nb.Part>

def New(ps: Parts(), qs: Parts()) -> Data:
  {Nb.Parts.are_new(ps, qs) == True{} : Bool}

# the home h is among qs
def Among(-qs: Parts(), +h: Nt.Home) -> Data:
  {Maybe.is_some(&2, Ob.Obj, Nb.Parts.find(qs, h)) == True{} : Bool}

def among.more(b: Bool, -o: Ob.Obj, -m: Maybe<&2, Ob.Obj>, h: {Maybe.is_some(&2, Ob.Obj, m) == True{} : Bool}) -> {Maybe.is_some(&2, Ob.Obj, Nb.Parts.find.if(b, o, u => m)) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      h

def among.first(+h: Nt.Home, +o: Ob.Obj, +qs: Parts()) -> Among(Con{Pt.Part{h, o}, qs}, h):
  %Equal.sym(Cmp, Hm.Home.cmp(h, h), EQ{}, O.home.refl(h)) : {Maybe.is_some(&2, Ob.Obj, Nb.Parts.find.if(Cmp.is_eq(_), o, u => Nb.Parts.find(qs, h))) == True{} : Bool}
  {==}

def new.head(+h: Nt.Home, +o: Ob.Obj, +rest: Parts(), +qs: Parts(), n: New(Con{Pt.Part{h, o}, rest}, qs)) -> {Maybe.is_some(&2, Ob.Obj, Nb.Parts.find(qs, h)) == False{} : Bool}:
  K.not.t(Maybe.is_some(&2, Ob.Obj, Nb.Parts.find(qs, h)), K.and.l(Bool.not(Maybe.is_some(&2, Ob.Obj, Nb.Parts.find(qs, h))), Nb.Parts.are_new(rest, Con{Pt.Part{h, o}, qs}), n))

def new.rest(+h: Nt.Home, +o: Ob.Obj, +rest: Parts(), +qs: Parts(), n: New(Con{Pt.Part{h, o}, rest}, qs)) -> New(rest, Con{Pt.Part{h, o}, qs}):
  K.and.r(Bool.not(Maybe.is_some(&2, Ob.Obj, Nb.Parts.find(qs, h))), Nb.Parts.are_new(rest, Con{Pt.Part{h, o}, qs}), n)

# a home that is new is not h, which is there already
def apart(b: Bool, +h: Nt.Home, +i: Nt.Home, +qs: Parts(), eb: {Cmp.is_eq(Hm.Home.cmp(h, i)) == b : Bool}, a: Among(qs, h), n: {Maybe.is_some(&2, Ob.Obj, Nb.Parts.find(qs, i)) == False{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Equal.trans(Bool, True{}, Maybe.is_some(&2, Ob.Obj, Nb.Parts.find(qs, h)), False{}, Equal.sym(Bool, Maybe.is_some(&2, Ob.Obj, Nb.Parts.find(qs, h)), True{}, a),
        (%Equal.sym(Nt.Home, h, i, O.home.eq(h, i, Wo.is_eq.cmp(Hm.Home.cmp(h, i), eb))) : {Maybe.is_some(&2, Ob.Obj, Nb.Parts.find(qs, _)) == False{} : Bool}; n))
    case False{}:
      {==}

# h, which is there already, has no edit and is not found among the new ones
def once(ps: Parts(), +qs: Parts(), +h: Nt.Home, +a: Among(qs, h), +n: New(ps, qs)) -> {Tu.Edited(Ob.Obj, Nb.Parts.edits(ps), h) == None{} : Maybe<&2, Be.Edit<Ob.Obj>>}:
  match ps:
    case Nil{}:
      {==}
    case Con{Pt.Part{+i, +o}, +rest}:
      %Equal.sym(Bool, Cmp.is_eq(Hm.Home.cmp(h, i)), False{}, apart(Cmp.is_eq(Hm.Home.cmp(h, i)), h, i, qs, {==}, a, new.head(i, o, rest, qs, n))) :
        {Tu.Edited.if(Ob.Obj, _, Be.Edit{i, None{}, Some{o}}, Tu.Edited(Ob.Obj, Nb.Parts.edits(rest), h)) == None{} : Maybe<&2, Be.Edit<Ob.Obj>>}
      once(rest, Con{Pt.Part{i, o}, qs}, h, among.more(Nb.Home.is_eq(h, i), o, Nb.Parts.find(qs, h), a), new.rest(i, o, rest, qs, n))

def gone(ps: Parts(), +qs: Parts(), +h: Nt.Home, +a: Among(qs, h), +n: New(ps, qs)) -> {Nb.Parts.find(ps, h) == None{} : Maybe<&2, Ob.Obj>}:
  match ps:
    case Nil{}:
      {==}
    case Con{Pt.Part{+i, +o}, +rest}:
      %Equal.sym(Bool, Cmp.is_eq(Hm.Home.cmp(h, i)), False{}, apart(Cmp.is_eq(Hm.Home.cmp(h, i)), h, i, qs, {==}, a, new.head(i, o, rest, qs, n))) :
        {Nb.Parts.find.if(_, o, u => Nb.Parts.find(rest, h)) == None{} : Maybe<&2, Ob.Obj>}
      gone(rest, Con{Pt.Part{i, o}, qs}, h, among.more(Nb.Home.is_eq(h, i), o, Nb.Parts.find(qs, h), a), new.rest(i, o, rest, qs, n))

def def.of(h: Nt.Home, +qs: Parts(), a: Among(qs, Nt.Home.rt{}), n: {Maybe.is_some(&2, Ob.Obj, Nb.Parts.find(qs, h)) == False{} : Bool}) -> {Tu.Home.is_def(h) == True{} : Bool}:
  match h:
    case Nt.Home.def{_, _}:
      {==}
    case Nt.Home.rt{}:
      Equal.trans(Bool, False{}, Maybe.is_some(&2, Ob.Obj, Nb.Parts.find(qs, Nt.Home.rt{})), True{}, Equal.sym(Bool, Maybe.is_some(&2, Ob.Obj, Nb.Parts.find(qs, Nt.Home.rt{})), False{}, n), a)

# FACT: the edits are edits of the empty program
def fair(ps: Parts(), +qs: Parts(), +a: Among(qs, Nt.Home.rt{}), +n: New(ps, qs)) -> Tu.Fair(Ob.Obj, Nb.Parts.edits(ps), Nil{}):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Pt.Part{+h, +o}, +rest}:
      +m = new.rest(h, o, rest, qs, n)
      (def.of(h, qs, a, new.head(h, o, rest, qs, n)), ({==}, (once(rest, Con{Pt.Part{h, o}, qs}, h, among.first(h, o, qs), m),
        fair(rest, Con{Pt.Part{h, o}, qs}, among.more(Nb.Home.is_eq(Nt.Home.rt{}, h), o, Nb.Parts.find(qs, Nt.Home.rt{}), a), m))))

def after.if(b: Bool, +h: Nt.Home, +i: Nt.Home, +o: Ob.Obj, +m: Maybe<&2, Ob.Obj>, +f: Maybe<&2, Ob.Obj>, eb: {Cmp.is_eq(Hm.Home.cmp(h, i)) == b : Bool}, e: {b == True{} : Bool} -> {f == None{} : Maybe<&2, Ob.Obj>}) ->
  {E.First(Ob.Obj, f, S.At(Ob.Obj, Hm.Home.cmp(h, i), Some{o}, m)) == E.First(Ob.Obj, Nb.Parts.find.if(b, o, u => f), m) : Maybe<&2, Ob.Obj>}:
  match b:
    case True{}:
      %Equal.sym(Maybe<&2, Ob.Obj>, f, None{}, e({==})) : {E.First(Ob.Obj, _, S.At(Ob.Obj, Hm.Home.cmp(h, i), Some{o}, m)) == Some{o} : Maybe<&2, Ob.Obj>}
      %Equal.sym(Cmp, Hm.Home.cmp(h, i), EQ{}, Wo.is_eq.cmp(Hm.Home.cmp(h, i), eb)) : {S.At(Ob.Obj, _, Some{o}, m) == Some{o} : Maybe<&2, Ob.Obj>}
      {==}
    case False{}:
      %Equal.sym(Maybe<&2, Ob.Obj>, S.At(Ob.Obj, Hm.Home.cmp(h, i), Some{o}, m), m, G.at.no(Ob.Obj, Hm.Home.cmp(h, i), Some{o}, m, eb)) : {E.First(Ob.Obj, f, _) == E.First(Ob.Obj, f, m) : Maybe<&2, Ob.Obj>}
      {==}

def after.find(ps: Parts(), +qs: Parts(), +h: Nt.Home, +m: Maybe<&2, Ob.Obj>, +n: New(ps, qs)) -> {G.After(Ob.Obj, Nb.Parts.edits(ps), h, m) == E.First(Ob.Obj, Nb.Parts.find(ps, h), m) : Maybe<&2, Ob.Obj>}:
  match ps:
    case Nil{}:
      {==}
    case Con{Pt.Part{+i, +o}, +rest}:
      +k = new.rest(i, o, rest, qs, n)
      Equal.trans(Maybe<&2, Ob.Obj>, G.After(Ob.Obj, Nb.Parts.edits(rest), h, S.At(Ob.Obj, Hm.Home.cmp(h, i), Some{o}, m)), E.First(Ob.Obj, Nb.Parts.find(rest, h), S.At(Ob.Obj, Hm.Home.cmp(h, i), Some{o}, m)),
        E.First(Ob.Obj, Nb.Parts.find.if(Nb.Home.is_eq(h, i), o, u => Nb.Parts.find(rest, h)), m),
        after.find(rest, Con{Pt.Part{i, o}, qs}, h, S.At(Ob.Obj, Hm.Home.cmp(h, i), Some{o}, m), k),
        after.if(Nb.Home.is_eq(h, i), h, i, o, m, Nb.Parts.find(rest, h), {==},
          e => gone(rest, Con{Pt.Part{i, o}, qs}, h, (%O.home.eq(h, i, Wo.is_eq.cmp(Hm.Home.cmp(h, i), e)) : Among(Con{Pt.Part{_, o}, qs}, h); among.first(h, o, qs)), k)))

# The program
# -----------

def Rt(rt: Ob.Obj) -> Parts():
  [Pt.Part{Nt.Home.rt{}, rt}]

# FACT: one finds the homes in the program
def get(+ps: Parts(), +rt: Ob.Obj, +h: Nt.Home, n: New(ps, Rt(rt))) -> {G.Get(Ob.Obj, St.Homes.of(ps), h) == Nb.Parts.find(ps, h) : Maybe<&2, Ob.Obj>}:
  Equal.trans(Maybe<&2, Ob.Obj>, G.Get(Ob.Obj, St.Homes.of(ps), h), G.After(Ob.Obj, Nb.Parts.edits(ps), h, None{}), Nb.Parts.find(ps, h), G.edits.get(Ob.Obj, Nb.Parts.edits(ps), Nil{}, h, Unit{}),
    Equal.trans(Maybe<&2, Ob.Obj>, G.After(Ob.Obj, Nb.Parts.edits(ps), h, None{}), E.First(Ob.Obj, Nb.Parts.find(ps, h), None{}), Nb.Parts.find(ps, h), after.find(ps, Rt(rt), h, None{}, n), E.or.none(Ob.Obj, Nb.Parts.find(ps, h))))

def homes.is(+ps: Parts()) -> {G.Reg.edits(Ob.Obj, Nb.Parts.edits(ps), Nil{}) == St.Homes.of(ps) : G.Reg(Ob.Obj)}:
  {==}

def step.count(+o: Lk.Linked, m: Lk.Linked, +es: List<&2, Be.Edit<Ob.Obj>>, +deep: Nat) -> {Lk.Linked.count(Lk.Step.linked(Lk.Step.on(o, m, es, deep))) == Lk.Linked.count(m) : Nat}:
  match m:
    case Lk.Linked{_, _, _, _, _}:
      {==}

# the pages of the program are those of the homes
def paged.few(+rt: Ob.Obj, +ps: Parts(), +n: New(ps, Rt(rt)), +fits: {N.fits(Nu.n27(), Lk.Linked.count(Lk.Linked.edited(Lk.Linked.empty(), rt, Nb.Parts.edits(ps)))) == True{} : Bool}) -> St.Paged(Lk.Pages.depth(), St.Homes.of(ps), Nb.Parts.linked(rt, ps)):
  %Equal.sym(Lk.Linked, Nb.Parts.linked(rt, ps), Lk.Step.linked(Lk.Step.on(Lk.Linked.empty(), Lk.Linked.edited(Lk.Linked.empty(), rt, Nb.Parts.edits(ps)), Nb.Parts.edits(ps), Lk.Pages.depth())), Mk.parts(rt, ps)) : St.Paged(Lk.Pages.depth(), St.Homes.of(ps), _)
  %homes.is(ps) : St.Paged(Lk.Pages.depth(), _, Lk.Step.linked(Lk.Step.on(Lk.Linked.empty(), Lk.Linked.edited(Lk.Linked.empty(), rt, Nb.Parts.edits(ps)), Nb.Parts.edits(ps), Lk.Pages.depth())))
  Sp.step.paged(Lk.Linked.empty(), Lk.Pages.depth(), rt, Nb.Parts.edits(ps), Nil{}, Hs.deep(), Unit{}, fair(ps, Rt(rt), {==}, n), {==}, Sp.empty.paged(Lk.Pages.depth()), fits)

# FACT: the pages of the program are those of the homes
def paged(+rt: Ob.Obj, +ps: Parts(), +n: New(ps, Rt(rt)), fits: {Lk.Linked.fits(Nb.Parts.linked(rt, ps)) == True{} : Bool}) -> St.Paged(Lk.Pages.depth(), St.Homes.of(ps), Nb.Parts.linked(rt, ps)):
  paged.few(rt, ps, n,
    (%step.count(Lk.Linked.empty(), Lk.Linked.edited(Lk.Linked.empty(), rt, Nb.Parts.edits(ps)), Nb.Parts.edits(ps), Lk.Pages.depth()) : {N.fits(Nu.n27(), _) == True{} : Bool};
     %Mk.parts(rt, ps) : {N.fits(Nu.n27(), Lk.Linked.count(_)) == True{} : Bool};
     Fi.fits.count(Nb.Parts.linked(rt, ps), fits)))
