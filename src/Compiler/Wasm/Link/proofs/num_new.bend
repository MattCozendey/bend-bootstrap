# Link: the program of some homes
# ===============================
#
# Homes that are new, each of them once: their edits are edits of the empty program
# (fair), they are found in it (get), and the pages of the program are theirs (paged).

import Base
import ../../../Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../impl.bend as Lk
import ../numbers.bend as Nb
import ./num_order.bend as O
import ./num_sorted.bend as S
import ./num_reg.bend as G
import ./num_edit.bend as E
import ./num_hash.bend as Hs
import ./num_state.bend as St
import ./num_made.bend as Mk
import ./num_step.bend as Sp
import ./num_first.bend as Fi
import ../../../../Shared/proofs/split.bend as By
import ../../../../Shared/proofs/word.bend as W
import ./terms.bend as Te

def Parts() -> Data:
  List<&2, Nb.Part>

def New(ps: Parts(), qs: Parts()) -> Data:
  K.Yes(Nb.Parts.are_new(ps, qs))

# the home h is among qs
def Among(-qs: Parts(), +h: Nt.Home) -> Data:
  K.Yes(Maybe.is_some(&2, Ob.Obj, Nb.Parts.find(qs, h)))

def among.more(b: Bool, -o: Ob.Obj, -m: G.Obj(), h: K.Yes(Maybe.is_some(&2, Ob.Obj, m))) -> K.Yes(Maybe.is_some(&2, Ob.Obj, Nb.Parts.find.if(b, o, u => m))):
  match b:
    case True{}:
      {==}
    case False{}:
      h

def among.first(+h: Nt.Home, +o: Ob.Obj, +qs: Parts()) -> Among(Con{Nb.Part{h, o}, qs}, h):
  %Equal.sym(Cmp, Lk.Home.cmp(h, h), EQ{}, O.home.refl(h)) : {Maybe.is_some(&2, Ob.Obj, Nb.Parts.find.if(Cmp.is_eq(_), o, u => Nb.Parts.find(qs, h))) == True{} : Bool}
  {==}

def new.head(+h: Nt.Home, +o: Ob.Obj, +rest: Parts(), +qs: Parts(), n: New(Con{Nb.Part{h, o}, rest}, qs)) -> K.No(Maybe.is_some(&2, Ob.Obj, Nb.Parts.find(qs, h))):
  K.not.t(Maybe.is_some(&2, Ob.Obj, Nb.Parts.find(qs, h)), K.and.l(Bool.not(Maybe.is_some(&2, Ob.Obj, Nb.Parts.find(qs, h))), Nb.Parts.are_new(rest, Con{Nb.Part{h, o}, qs}), n))

def new.rest(+h: Nt.Home, +o: Ob.Obj, +rest: Parts(), +qs: Parts(), n: New(Con{Nb.Part{h, o}, rest}, qs)) -> New(rest, Con{Nb.Part{h, o}, qs}):
  K.and.r(Bool.not(Maybe.is_some(&2, Ob.Obj, Nb.Parts.find(qs, h))), Nb.Parts.are_new(rest, Con{Nb.Part{h, o}, qs}), n)

# a home that is new is not h, which is there already
def apart(b: Bool, +h: Nt.Home, +i: Nt.Home, +qs: Parts(), eb: {Cmp.is_eq(Lk.Home.cmp(h, i)) == b : Bool}, a: Among(qs, h), n: K.No(Maybe.is_some(&2, Ob.Obj, Nb.Parts.find(qs, i)))) -> K.No(b):
  match b:
    case True{}:
      %a : {_ == False{} : Bool}
      (%Equal.sym(Nt.Home, h, i, O.eq.cmp(h, i, eb)) : K.No(Maybe.is_some(&2, Ob.Obj, Nb.Parts.find(qs, _))); n)
    case False{}:
      {==}

# h, which is there already, has no edit and is not found among the new ones
def once(ps: Parts(), +qs: Parts(), +h: Nt.Home, +a: Among(qs, h), +n: New(ps, qs)) -> {E.Edited(Nb.Parts.edits(ps), h) == None{} : E.Edit()}:
  match ps:
    case Nil{}:
      {==}
    case Con{Nb.Part{+i, +o}, +rest}:
      %Equal.sym(Bool, Cmp.is_eq(Lk.Home.cmp(h, i)), False{}, apart(Cmp.is_eq(Lk.Home.cmp(h, i)), h, i, qs, {==}, a, new.head(i, o, rest, qs, n))) :
        {E.Edited.if(_, Lk.Edit{i, None{}, Some{o}}, E.Edited(Nb.Parts.edits(rest), h)) == None{} : E.Edit()}
      once(rest, Con{Nb.Part{i, o}, qs}, h, among.more(Nb.Home.is_eq(h, i), o, Nb.Parts.find(qs, h), a), new.rest(i, o, rest, qs, n))

def gone(ps: Parts(), +qs: Parts(), +h: Nt.Home, +a: Among(qs, h), +n: New(ps, qs)) -> {Nb.Parts.find(ps, h) == None{} : G.Obj()}:
  match ps:
    case Nil{}:
      {==}
    case Con{Nb.Part{+i, +o}, +rest}:
      %Equal.sym(Bool, Cmp.is_eq(Lk.Home.cmp(h, i)), False{}, apart(Cmp.is_eq(Lk.Home.cmp(h, i)), h, i, qs, {==}, a, new.head(i, o, rest, qs, n))) :
        {Nb.Parts.find.if(_, o, u => Nb.Parts.find(rest, h)) == None{} : G.Obj()}
      gone(rest, Con{Nb.Part{i, o}, qs}, h, among.more(Nb.Home.is_eq(h, i), o, Nb.Parts.find(qs, h), a), new.rest(i, o, rest, qs, n))

# FACT: the edits are edits of the empty program
def fair(ps: Parts(), +qs: Parts(), +a: Among(qs, Nt.Home.rt{}), +n: New(ps, qs)) -> E.Fair(Nb.Parts.edits(ps), Nil{}):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Nb.Part{+h, +o}, +rest}:
      +m = new.rest(h, o, rest, qs, n)
      ({\{Nt.Home.def: _ => _ => n2 => {==}; \{Nt.Home.rt: n2 => (%n2 : {_ == True{} : Bool}; a); \{}}} : @h2: Nt.Home -> @n2: K.No(Maybe.is_some(&2, Ob.Obj, Nb.Parts.find(qs, h2))) -> K.Yes(E.Def.is(h2))}(h, new.head(h, o, rest, qs, n)), ({==}, (once(rest, Con{Nb.Part{h, o}, qs}, h, among.first(h, o, qs), m),
        fair(rest, Con{Nb.Part{h, o}, qs}, among.more(Nb.Home.is_eq(Nt.Home.rt{}, h), o, Nb.Parts.find(qs, Nt.Home.rt{}), a), m))))

def after.find(ps: Parts(), +qs: Parts(), +h: Nt.Home, +m: G.Obj(), +n: New(ps, qs)) -> {G.After(Nb.Parts.edits(ps), h, m) == E.First(Ob.Obj, Nb.Parts.find(ps, h), m) : G.Obj()}:
  match ps:
    case Nil{}:
      {==}
    case Con{Nb.Part{+i, +o}, +rest}:
      -t2 = Nb.Parts.find(rest, h)
      +t1 = S.At(Ob.Obj, Lk.Home.cmp(h, i), Some{o}, m)
      +k = new.rest(i, o, rest, qs, n)
      %By.bool(Nb.Home.is_eq(h, i), b => @eb: {Cmp.is_eq(Lk.Home.cmp(h, i)) == b : Bool} -> @e2: (K.Yes(b) -> {t2 == None{} : G.Obj()}) -> {E.First(Ob.Obj, t2, t1) == E.First(Ob.Obj, Nb.Parts.find.if(b, o, u2 => t2), m) : G.Obj()}, eb => e2 => (%Equal.sym(G.Obj(), t2, None{}, e2({==})) : {E.First(Ob.Obj, _, t1) == Some{o} : G.Obj()}; %Equal.sym(Cmp, Lk.Home.cmp(h, i), EQ{}, W.is_eq.cmp(Lk.Home.cmp(h, i), eb)) : {S.At(Ob.Obj, _, Some{o}, m) == Some{o} : G.Obj()}; {==}), eb => e2 => (%Equal.sym(G.Obj(), t1, m, E.at.no(Ob.Obj, Lk.Home.cmp(h, i), Some{o}, m, eb)) : {E.First(Ob.Obj, t2, _) == E.First(Ob.Obj, t2, m) : G.Obj()}; {==}))({==})(e => gone(rest, Con{Nb.Part{i, o}, qs}, h, (%O.eq.cmp(h, i, e) : Among(Con{Nb.Part{_, o}, qs}, h); among.first(h, o, qs)), k)) : {G.After(Nb.Parts.edits(rest), h, t1) == _ : G.Obj()}
      after.find(rest, Con{Nb.Part{i, o}, qs}, h, t1, k)

# The program
# -----------

def Rt(rt: Ob.Obj) -> Parts():
  [Nb.Part{Nt.Home.rt{}, rt}]

# FACT: one finds the homes in the program
def get(+ps: Parts(), +rt: Ob.Obj, +h: Nt.Home, n: New(ps, Rt(rt))) -> {G.Get(St.Homes.of(ps), h) == Nb.Parts.find(ps, h) : G.Obj()}:
  %E.or.none(Ob.Obj, Nb.Parts.find(ps, h)) : {G.Get(St.Homes.of(ps), h) == _ : G.Obj()}
  %after.find(ps, Rt(rt), h, None{}, n) : {G.Get(St.Homes.of(ps), h) == _ : G.Obj()}
  G.edits.get(Nb.Parts.edits(ps), Nil{}, h, Unit{})

def homes.is(+ps: Parts()) -> {G.Reg.edits(Nb.Parts.edits(ps), Nil{}) == St.Homes.of(ps) : G.Reg()}:
  {==}

def step.count(+o: Lk.Linked, m: Lk.Linked, +es: List<&2, Lk.Edit>, +deep: Nat) -> {Lk.Linked.count(Lk.Step.linked(Lk.Step.on(o, m, es, deep))) == Lk.Linked.count(m) : Nat}:
  match m:
    case Lk.Linked{_, _, _, _, _}:
      {==}

# the pages of the program are those of the homes
def paged.few(+rt: Ob.Obj, +ps: Parts(), +n: New(ps, Rt(rt)), +fits: K.Yes(N.fits(27n, Lk.Linked.count(Lk.Linked.edited(Lk.Linked.empty(), rt, Nb.Parts.edits(ps)))))) -> St.Paged(Lk.Pages.depth(), St.Homes.of(ps), Nb.Parts.linked(rt, ps)):
  %Equal.sym(Lk.Linked, Nb.Parts.linked(rt, ps), Te.linked.on(rt, ps), Mk.parts(rt, ps)) : St.Paged(Lk.Pages.depth(), St.Homes.of(ps), _)
  %homes.is(ps) : St.Paged(Lk.Pages.depth(), _, Te.linked.on(rt, ps))
  Sp.step.paged(Lk.Linked.empty(), Lk.Pages.depth(), rt, Nb.Parts.edits(ps), Nil{}, Hs.deep(), Unit{}, fair(ps, Rt(rt), {==}, n), {==}, Sp.empty.paged(Lk.Pages.depth()), fits)

# FACT: the pages of the program are those of the homes
def paged(+rt: Ob.Obj, +ps: Parts(), +n: New(ps, Rt(rt)), fits: K.Yes(Te.fits.linked(rt, ps))) -> St.Paged(Lk.Pages.depth(), St.Homes.of(ps), Nb.Parts.linked(rt, ps)):
  paged.few(rt, ps, n,
    (%step.count(Lk.Linked.empty(), Lk.Linked.edited(Lk.Linked.empty(), rt, Nb.Parts.edits(ps)), Nb.Parts.edits(ps), Lk.Pages.depth()) : K.Yes(N.fits(27n, _));
     %Mk.parts(rt, ps) : K.Yes(N.fits(27n, Lk.Linked.count(_)));
     Fi.fits.count(Nb.Parts.linked(rt, ps), fits)))
