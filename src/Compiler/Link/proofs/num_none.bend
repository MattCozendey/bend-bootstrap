# Link: a program without homes
# =============================
#
# It has only the runtime: no function of a home, no page, and no function without a place.

import Base
import ../../Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../shared/wasm/kit.bend as K
import ../impl.bend as Lk
import ../numbers.bend as Nb
import ./num_hash.bend as Hs
import ./num_state.bend as St
import ./num_pages.bend as Pa
import ./num_step.bend as Sp
import ./num_new.bend as Nw
import ./num_same.bend as Sa
import ./num_made.bend as Mk

def L(rt: Ob.Obj) -> Lk.Linked:
  Nb.Parts.linked(rt, Nil{})

def made.count(+rt: Ob.Obj, +deep: Nat) -> {Lk.Linked.count(Lk.Step.linked(Lk.Step.on(Lk.Linked.empty(), Lk.Linked.edited(Lk.Linked.empty(), rt, Nil{}), Nil{}, deep))) == 0n : Nat}:
  {==}

def made.layout(+rt: Ob.Obj, +deep: Nat) -> {Lk.Linked.layout(Lk.Step.linked(Lk.Step.on(Lk.Linked.empty(), Lk.Linked.edited(Lk.Linked.empty(), rt, Nil{}), Nil{}, deep))) == Lk.Layout{U32.from_nat(Lk.Runtime.end(rt)), 4n} : Lk.Layout}:
  {==}

def made.width(+rt: Ob.Obj, +deep: Nat) -> {Lk.Linked.width(Lk.Step.linked(Lk.Step.on(Lk.Linked.empty(), Lk.Linked.edited(Lk.Linked.empty(), rt, Nil{}), Nil{}, deep))) == 0 : U32}:
  {==}

def made.pages(+rt: Ob.Obj, +deep: Nat, +dp: Hs.Deep(deep)) -> {Lk.Linked.pages(Lk.Step.linked(Lk.Step.on(Lk.Linked.empty(), Lk.Linked.edited(Lk.Linked.empty(), rt, Nil{}), Nil{}, deep))) == Lk.Pages.none{} : Lk.Pages}:
  +y = {Lk.Layout{U32.from_nat(Lk.Runtime.end(rt)), 4n} : Lk.Layout}
  Sa.right.same(deep, Nil{}, 0, y, Lk.Linked.pages(Lk.Step.linked(Lk.Step.on(Lk.Linked.empty(), Lk.Linked.edited(Lk.Linked.empty(), rt, Nil{}), Nil{}, deep))), Lk.Pages.none{}, dp,
    Sp.paged.right(deep, Nil{}, Lk.Step.linked(Lk.Step.on(Lk.Linked.empty(), Lk.Linked.edited(Lk.Linked.empty(), rt, Nil{}), Nil{}, deep)),
      Sp.step.paged(Lk.Linked.empty(), deep, rt, Nil{}, Nil{}, dp, Unit{}, Unit{}, {==}, Sp.empty.paged(deep), {==})),
    (Sp.empty.good(deep, 0n, y, deep), (Sp.empty.sound(deep, deep, Nil{}, 0, 0n), Unit{})))

def l.is(+rt: Ob.Obj) -> {L(rt) == Lk.Step.linked(Lk.Step.on(Lk.Linked.empty(), Lk.Linked.edited(Lk.Linked.empty(), rt, Nil{}), Nil{}, Lk.Pages.depth())) : Lk.Linked}:
  Mk.parts(rt, Nil{})

# FACT: it has no function of a home
def none.count(+rt: Ob.Obj) -> {Lk.Linked.count(L(rt)) == 0n : Nat}:
  %Equal.sym(Lk.Linked, L(rt), Lk.Step.linked(Lk.Step.on(Lk.Linked.empty(), Lk.Linked.edited(Lk.Linked.empty(), rt, Nil{}), Nil{}, Lk.Pages.depth())), l.is(rt)) : {Lk.Linked.count(_) == 0n : Nat}
  made.count(rt, Lk.Pages.depth())

# FACT: no page
def none.width(+rt: Ob.Obj) -> {Lk.Linked.width(L(rt)) == 0 : U32}:
  %Equal.sym(Lk.Linked, L(rt), Lk.Step.linked(Lk.Step.on(Lk.Linked.empty(), Lk.Linked.edited(Lk.Linked.empty(), rt, Nil{}), Nil{}, Lk.Pages.depth())), l.is(rt)) : {Lk.Linked.width(_) == 0 : U32}
  made.width(rt, Lk.Pages.depth())

def none.pages(+rt: Ob.Obj) -> {Lk.Linked.pages(L(rt)) == Lk.Pages.none{} : Lk.Pages}:
  %Equal.sym(Lk.Linked, L(rt), Lk.Step.linked(Lk.Step.on(Lk.Linked.empty(), Lk.Linked.edited(Lk.Linked.empty(), rt, Nil{}), Nil{}, Lk.Pages.depth())), l.is(rt)) : {Lk.Linked.pages(_) == Lk.Pages.none{} : Lk.Pages}
  made.pages(rt, Lk.Pages.depth(), Hs.deep())

def none.layout(+rt: Ob.Obj) -> {Lk.Linked.layout(L(rt)) == Lk.Layout{U32.from_nat(Lk.Runtime.end(rt)), 4n} : Lk.Layout}:
  %Equal.sym(Lk.Linked, L(rt), Lk.Step.linked(Lk.Step.on(Lk.Linked.empty(), Lk.Linked.edited(Lk.Linked.empty(), rt, Nil{}), Nil{}, Lk.Pages.depth())), l.is(rt)) : {Lk.Linked.layout(_) == Lk.Layout{U32.from_nat(Lk.Runtime.end(rt)), 4n} : Lk.Layout}
  made.layout(rt, Lk.Pages.depth())
