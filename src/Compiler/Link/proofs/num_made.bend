# Link: a program as the step that makes it
# =========================================
#
# Bend compares two forms as they are written, or goes through all of them. So the fields
# of a program are compared one by one: each of them is written alike.

import Base
import ../../Object/impl.bend as Ob
import ../../shared/wasm/kit.bend as K
import ../impl.bend as Lk
import ../numbers.bend as Nb

def Same(a: Lk.Linked, b: Lk.Linked) -> Data:
  match a b:
    case Lk.Linked{r1, m1, l1, n1, t1} Lk.Linked{r2, m2, l2, n2, t2}:
      K.P2({r1 == r2 : Ob.Obj}, K.P2({m1 == m2 : Lk.Homes<Lk.Member>}, K.P2({l1 == l2 : Lk.Labels}, K.P2({n1 == n2 : Nat}, {t1 == t2 : Lk.Pages}))))

def eq(a: Lk.Linked, b: Lk.Linked, h: Same(a, b)) -> {a == b : Lk.Linked}:
  match a b:
    case Lk.Linked{+r1, +m1, +l1, +n1, +t1} Lk.Linked{+r2, +m2, +l2, +n2, +t2}:
      (e1, h1) = h
      (e2, h2) = h1
      (e3, h3) = h2
      (e4, e5) = h3
      %e1 : {Lk.Linked{r1, m1, l1, n1, t1} == Lk.Linked{_, m2, l2, n2, t2} : Lk.Linked}
      %e2 : {Lk.Linked{r1, m1, l1, n1, t1} == Lk.Linked{r1, _, l2, n2, t2} : Lk.Linked}
      %e3 : {Lk.Linked{r1, m1, l1, n1, t1} == Lk.Linked{r1, m1, _, n2, t2} : Lk.Linked}
      %e4 : {Lk.Linked{r1, m1, l1, n1, t1} == Lk.Linked{r1, m1, l1, _, t2} : Lk.Linked}
      %e5 : {Lk.Linked{r1, m1, l1, n1, t1} == Lk.Linked{r1, m1, l1, n1, _} : Lk.Linked}
      {==}

# Steps
# -----
#
# Each fact here is for variables. So Bend stops at them, and does not go through the tree
# of the pages, whose depth is a constant in Linked.step.

# whether a step can start from the program l
def Starts(+l: Lk.Linked, +rt: Ob.Obj, +es: List<&2, Lk.Edit>) -> Bool:
  Bool.or(Nat.is_eq(Lk.Linked.count(l), 0n), Lk.Layout.is_eq(Lk.Linked.layout(l), Lk.Linked.layout(Lk.Linked.edited(l, rt, es))))

def step.is(+l: Lk.Linked, +rt: Ob.Obj, +es: List<&2, Lk.Edit>) -> {Lk.Linked.step(l, rt, es) == Lk.Step.if(Starts(l, rt, es), l, Lk.Linked.edited(l, rt, es), es, Lk.Pages.depth()) : Lk.Step}:
  {==}

def step.true(+l: Lk.Linked, +m: Lk.Linked, +es: List<&2, Lk.Edit>, +deep: Nat) -> {Lk.Step.if(True{}, l, m, es, deep) == Lk.Step.on(l, m, es, deep) : Lk.Step}:
  {==}

# the homes of the program m as the edits that make it
def Again(+m: Lk.Linked) -> List<&2, Lk.Edit>:
  Lk.Homes.edits(Lk.Homes.once(Lk.Homes.all(Lk.Linked.members(m)), Lk.Homes.none(Unit)), Lk.Linked.members(m))

def step.false(+l: Lk.Linked, +m: Lk.Linked, +es: List<&2, Lk.Edit>, +deep: Nat) -> {Lk.Step.if(False{}, l, m, es, deep) == Lk.Step.on(Lk.Linked.empty(), Lk.Linked.edited(Lk.Linked.empty(), Lk.Linked.runtime(m), Again(m)), Again(m), deep) : Lk.Step}:
  {==}

# FACT: a step from a program with the same layout, or with no function
def step.on(+l: Lk.Linked, +rt: Ob.Obj, +es: List<&2, Lk.Edit>, e: {Starts(l, rt, es) == True{} : Bool}) -> {Lk.Linked.step(l, rt, es) == Lk.Step.on(l, Lk.Linked.edited(l, rt, es), es, Lk.Pages.depth()) : Lk.Step}:
  Equal.trans(Lk.Step, Lk.Linked.step(l, rt, es), Lk.Step.if(Starts(l, rt, es), l, Lk.Linked.edited(l, rt, es), es, Lk.Pages.depth()), Lk.Step.on(l, Lk.Linked.edited(l, rt, es), es, Lk.Pages.depth()), step.is(l, rt, es),
    (%Equal.sym(Bool, Starts(l, rt, es), True{}, e) : {Lk.Step.if(_, l, Lk.Linked.edited(l, rt, es), es, Lk.Pages.depth()) == Lk.Step.on(l, Lk.Linked.edited(l, rt, es), es, Lk.Pages.depth()) : Lk.Step}; step.true(l, Lk.Linked.edited(l, rt, es), es, Lk.Pages.depth())))

# FACT: a step to another layout starts from nothing
def step.new(+l: Lk.Linked, +rt: Ob.Obj, +es: List<&2, Lk.Edit>, e: {Starts(l, rt, es) == False{} : Bool}) ->
  {Lk.Linked.step(l, rt, es) == Lk.Step.on(Lk.Linked.empty(), Lk.Linked.edited(Lk.Linked.empty(), Lk.Linked.runtime(Lk.Linked.edited(l, rt, es)), Again(Lk.Linked.edited(l, rt, es))), Again(Lk.Linked.edited(l, rt, es)), Lk.Pages.depth()) : Lk.Step}:
  Equal.trans(Lk.Step, Lk.Linked.step(l, rt, es), Lk.Step.if(Starts(l, rt, es), l, Lk.Linked.edited(l, rt, es), es, Lk.Pages.depth()),
    Lk.Step.on(Lk.Linked.empty(), Lk.Linked.edited(Lk.Linked.empty(), Lk.Linked.runtime(Lk.Linked.edited(l, rt, es)), Again(Lk.Linked.edited(l, rt, es))), Again(Lk.Linked.edited(l, rt, es)), Lk.Pages.depth()), step.is(l, rt, es),
    (%Equal.sym(Bool, Starts(l, rt, es), False{}, e) : {Lk.Step.if(_, l, Lk.Linked.edited(l, rt, es), es, Lk.Pages.depth()) == Lk.Step.on(Lk.Linked.empty(), Lk.Linked.edited(Lk.Linked.empty(), Lk.Linked.runtime(Lk.Linked.edited(l, rt, es)), Again(Lk.Linked.edited(l, rt, es))), Again(Lk.Linked.edited(l, rt, es)), Lk.Pages.depth()) : Lk.Step};
     step.false(l, Lk.Linked.edited(l, rt, es), es, Lk.Pages.depth())))

def empty.starts(+rt: Ob.Obj, +es: List<&2, Lk.Edit>) -> {Starts(Lk.Linked.empty(), rt, es) == True{} : Bool}:
  {==}

def parts.same(+rt: Ob.Obj, +ps: List<&2, Nb.Part>) -> {Lk.Step.linked(Lk.Linked.step(Lk.Linked.empty(), rt, Nb.Parts.edits(ps))) == Nb.Parts.linked(rt, ps) : Lk.Linked}:
  eq(Lk.Step.linked(Lk.Linked.step(Lk.Linked.empty(), rt, Nb.Parts.edits(ps))), Nb.Parts.linked(rt, ps), ({==}, ({==}, ({==}, ({==}, {==})))))

# FACT: the program of the homes ps is one step from nothing
def parts(+rt: Ob.Obj, +ps: List<&2, Nb.Part>) -> {Nb.Parts.linked(rt, ps) == Lk.Step.linked(Lk.Step.on(Lk.Linked.empty(), Lk.Linked.edited(Lk.Linked.empty(), rt, Nb.Parts.edits(ps)), Nb.Parts.edits(ps), Lk.Pages.depth())) : Lk.Linked}:
  Equal.trans(Lk.Linked, Nb.Parts.linked(rt, ps), Lk.Step.linked(Lk.Linked.step(Lk.Linked.empty(), rt, Nb.Parts.edits(ps))),
    Lk.Step.linked(Lk.Step.on(Lk.Linked.empty(), Lk.Linked.edited(Lk.Linked.empty(), rt, Nb.Parts.edits(ps)), Nb.Parts.edits(ps), Lk.Pages.depth())),
    Equal.sym(Lk.Linked, Lk.Step.linked(Lk.Linked.step(Lk.Linked.empty(), rt, Nb.Parts.edits(ps))), Nb.Parts.linked(rt, ps), parts.same(rt, ps)),
    Equal.cong(Lk.Step, Lk.Linked, s => Lk.Step.linked(s), Lk.Linked.step(Lk.Linked.empty(), rt, Nb.Parts.edits(ps)), Lk.Step.on(Lk.Linked.empty(), Lk.Linked.edited(Lk.Linked.empty(), rt, Nb.Parts.edits(ps)), Nb.Parts.edits(ps), Lk.Pages.depth()),
      step.on(Lk.Linked.empty(), rt, Nb.Parts.edits(ps), empty.starts(rt, Nb.Parts.edits(ps)))))
