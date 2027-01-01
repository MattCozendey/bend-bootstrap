# Link: a program as the step that makes it
# =========================================
#
# Bend compares two forms as they are written, or goes through all of them. So the fields
# of a program are compared one by one: each of them is written alike.

import Base
import ../../Object/impl.bend as Ob
import ../../../../Shared/proofs/kit.bend as K
import ../impl.bend as Lk
import ../../../shared/homes.bend as Hm
import ../../../shared/label.bend as Lb
import ../numbers.bend as Nb
import ../../../shared/backend.bend as Be

def Same(a: Lk.Linked, b: Lk.Linked) -> Data:
  match a b:
    case Lk.Linked{r1, m1, l1, n1, t1} Lk.Linked{r2, m2, l2, n2, t2}:
      K.P2({r1 == r2 : Ob.Obj}, K.P2({m1 == m2 : Hm.Homes<Lk.Member>}, K.P2({l1 == l2 : Lb.Labels}, K.P2({n1 == n2 : Nat}, {t1 == t2 : Lk.Pages}))))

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
def Starts(+l: Lk.Linked, +rt: Ob.Obj, +es: List<&2, Be.Edit<Ob.Obj>>) -> Bool:
  Bool.or(Nat.is_eq(Lk.Linked.count(l), 0n), Lk.Layout.is_eq(Lk.Linked.layout(l), Lk.Linked.layout(Lk.Linked.edited(l, rt, es))))

# the homes of the program m as the edits that make it
def Again(+m: Lk.Linked) -> List<&2, Be.Edit<Ob.Obj>>:
  Lk.Homes.edits(Hm.Homes.once(Lk.Homes.all(Lk.Linked.members(m)), Hm.Homes.none(Unit)), Lk.Linked.members(m))

# m is made from nothing
def Anew(+m: Lk.Linked, +deep: Nat) -> Lk.Step:
  Lk.Step.on(Lk.Linked.empty(), Lk.Linked.edited(Lk.Linked.empty(), Lk.Linked.runtime(m), Again(m)), Again(m), deep)

# the step before the look at the names
def Tried(+l: Lk.Linked, +rt: Ob.Obj, +es: List<&2, Be.Edit<Ob.Obj>>, +deep: Nat) -> Lk.Step:
  Lk.Step.if(Starts(l, rt, es), l, Lk.Linked.edited(l, rt, es), es, deep)

def step.is(+l: Lk.Linked, +rt: Ob.Obj, +es: List<&2, Be.Edit<Ob.Obj>>) -> {Lk.Linked.step(l, rt, es) == Lk.Step.again(Lk.Step.keeps(Tried(l, rt, es, Lk.Pages.depth())), Tried(l, rt, es, Lk.Pages.depth()), Lk.Pages.depth()) : Lk.Step}:
  {==}

def step.true(+l: Lk.Linked, +m: Lk.Linked, +es: List<&2, Be.Edit<Ob.Obj>>, +deep: Nat) -> {Lk.Step.on(l, m, es, deep) == Lk.Step.if(True{}, l, m, es, deep) : Lk.Step}:
  {==}

def step.false(+l: Lk.Linked, +m: Lk.Linked, +es: List<&2, Be.Edit<Ob.Obj>>, +deep: Nat) -> {Anew(m, deep) == Lk.Step.if(False{}, l, m, es, deep) : Lk.Step}:
  {==}

def again.true(+s: Lk.Step, +deep: Nat) -> {s == Lk.Step.again(True{}, s, deep) : Lk.Step}:
  {==}

def again.false(+s: Lk.Step, +deep: Nat) -> {Anew(Lk.Step.linked(s), deep) == Lk.Step.again(False{}, s, deep) : Lk.Step}:
  {==}

# from nothing no name is left as it was
def anew.keeps(+m: Lk.Linked, +deep: Nat) -> {True{} == Lk.Step.keeps(Anew(m, deep)) : Bool}:
  {==}

def tried.on(+l: Lk.Linked, +rt: Ob.Obj, +es: List<&2, Be.Edit<Ob.Obj>>, +deep: Nat, e: {Starts(l, rt, es) == True{} : Bool}) -> {Lk.Step.on(l, Lk.Linked.edited(l, rt, es), es, deep) == Tried(l, rt, es, deep) : Lk.Step}:
  %Equal.sym(Bool, Starts(l, rt, es), True{}, e) : {Lk.Step.on(l, Lk.Linked.edited(l, rt, es), es, deep) == Lk.Step.if(_, l, Lk.Linked.edited(l, rt, es), es, deep) : Lk.Step}
  step.true(l, Lk.Linked.edited(l, rt, es), es, deep)

def tried.new(+l: Lk.Linked, +rt: Ob.Obj, +es: List<&2, Be.Edit<Ob.Obj>>, +deep: Nat, e: {Starts(l, rt, es) == False{} : Bool}) -> {Anew(Lk.Linked.edited(l, rt, es), deep) == Tried(l, rt, es, deep) : Lk.Step}:
  %Equal.sym(Bool, Starts(l, rt, es), False{}, e) : {Anew(Lk.Linked.edited(l, rt, es), deep) == Lk.Step.if(_, l, Lk.Linked.edited(l, rt, es), es, deep) : Lk.Step}
  step.false(l, Lk.Linked.edited(l, rt, es), es, deep)

# the step t is s, when the names stay
def kept(+s: Lk.Step, +t: Lk.Step, +deep: Nat, +e: {s == t : Lk.Step}, k: {Lk.Step.keeps(s) == True{} : Bool}) -> {Lk.Step.again(Lk.Step.keeps(t), t, deep) == s : Lk.Step}:
  %e : {Lk.Step.again(Lk.Step.keeps(_), _, deep) == s : Lk.Step}
  %Equal.sym(Bool, Lk.Step.keeps(s), True{}, k) : {Lk.Step.again(_, s, deep) == s : Lk.Step}
  %again.true(s, deep) : {_ == s : Lk.Step}
  {==}

def renamed(+s: Lk.Step, +t: Lk.Step, +deep: Nat, +e: {s == t : Lk.Step}, k: {Lk.Step.keeps(s) == False{} : Bool}) -> {Lk.Step.again(Lk.Step.keeps(t), t, deep) == Anew(Lk.Step.linked(s), deep) : Lk.Step}:
  %e : {Lk.Step.again(Lk.Step.keeps(_), _, deep) == Anew(Lk.Step.linked(s), deep) : Lk.Step}
  %Equal.sym(Bool, Lk.Step.keeps(s), False{}, k) : {Lk.Step.again(_, s, deep) == Anew(Lk.Step.linked(s), deep) : Lk.Step}
  %again.false(s, deep) : {_ == Anew(Lk.Step.linked(s), deep) : Lk.Step}
  {==}

# FACT: a step from a program with the same layout, or with no function, whose names stay
def step.on(+l: Lk.Linked, +rt: Ob.Obj, +es: List<&2, Be.Edit<Ob.Obj>>, +e: {Starts(l, rt, es) == True{} : Bool}, k: {Lk.Step.keeps(Lk.Step.on(l, Lk.Linked.edited(l, rt, es), es, Lk.Pages.depth())) == True{} : Bool}) ->
  {Lk.Linked.step(l, rt, es) == Lk.Step.on(l, Lk.Linked.edited(l, rt, es), es, Lk.Pages.depth()) : Lk.Step}:
  Equal.trans(Lk.Step, Lk.Linked.step(l, rt, es), Lk.Step.again(Lk.Step.keeps(Tried(l, rt, es, Lk.Pages.depth())), Tried(l, rt, es, Lk.Pages.depth()), Lk.Pages.depth()), Lk.Step.on(l, Lk.Linked.edited(l, rt, es), es, Lk.Pages.depth()),
    step.is(l, rt, es), kept(Lk.Step.on(l, Lk.Linked.edited(l, rt, es), es, Lk.Pages.depth()), Tried(l, rt, es, Lk.Pages.depth()), Lk.Pages.depth(), tried.on(l, rt, es, Lk.Pages.depth(), e), k))

# FACT: when not all names stay, it is made again
def step.named(+l: Lk.Linked, +rt: Ob.Obj, +es: List<&2, Be.Edit<Ob.Obj>>, +e: {Starts(l, rt, es) == True{} : Bool}, k: {Lk.Step.keeps(Lk.Step.on(l, Lk.Linked.edited(l, rt, es), es, Lk.Pages.depth())) == False{} : Bool}) ->
  {Lk.Linked.step(l, rt, es) == Anew(Lk.Step.linked(Lk.Step.on(l, Lk.Linked.edited(l, rt, es), es, Lk.Pages.depth())), Lk.Pages.depth()) : Lk.Step}:
  Equal.trans(Lk.Step, Lk.Linked.step(l, rt, es), Lk.Step.again(Lk.Step.keeps(Tried(l, rt, es, Lk.Pages.depth())), Tried(l, rt, es, Lk.Pages.depth()), Lk.Pages.depth()), Anew(Lk.Step.linked(Lk.Step.on(l, Lk.Linked.edited(l, rt, es), es, Lk.Pages.depth())), Lk.Pages.depth()),
    step.is(l, rt, es), renamed(Lk.Step.on(l, Lk.Linked.edited(l, rt, es), es, Lk.Pages.depth()), Tried(l, rt, es, Lk.Pages.depth()), Lk.Pages.depth(), tried.on(l, rt, es, Lk.Pages.depth(), e), k))

# FACT: a step to another layout starts from nothing
def step.new(+l: Lk.Linked, +rt: Ob.Obj, +es: List<&2, Be.Edit<Ob.Obj>>, +e: {Starts(l, rt, es) == False{} : Bool}) ->
  {Lk.Linked.step(l, rt, es) == Anew(Lk.Linked.edited(l, rt, es), Lk.Pages.depth()) : Lk.Step}:
  Equal.trans(Lk.Step, Lk.Linked.step(l, rt, es), Lk.Step.again(Lk.Step.keeps(Tried(l, rt, es, Lk.Pages.depth())), Tried(l, rt, es, Lk.Pages.depth()), Lk.Pages.depth()), Anew(Lk.Linked.edited(l, rt, es), Lk.Pages.depth()),
    step.is(l, rt, es), kept(Anew(Lk.Linked.edited(l, rt, es), Lk.Pages.depth()), Tried(l, rt, es, Lk.Pages.depth()), Lk.Pages.depth(), tried.new(l, rt, es, Lk.Pages.depth(), e),
      Equal.sym(Bool, True{}, Lk.Step.keeps(Anew(Lk.Linked.edited(l, rt, es), Lk.Pages.depth())), anew.keeps(Lk.Linked.edited(l, rt, es), Lk.Pages.depth()))))

def empty.starts(+rt: Ob.Obj, +es: List<&2, Be.Edit<Ob.Obj>>) -> {Starts(Lk.Linked.empty(), rt, es) == True{} : Bool}:
  {==}

def empty.keeps(+m: Lk.Linked, +es: List<&2, Be.Edit<Ob.Obj>>, +deep: Nat) -> {Lk.Step.keeps(Lk.Step.on(Lk.Linked.empty(), m, es, deep)) == True{} : Bool}:
  {==}

def parts.same(+rt: Ob.Obj, +ps: List<&2, Nb.Part>) -> {Lk.Step.linked(Lk.Linked.step(Lk.Linked.empty(), rt, Nb.Parts.edits(ps))) == Nb.Parts.linked(rt, ps) : Lk.Linked}:
  eq(Lk.Step.linked(Lk.Linked.step(Lk.Linked.empty(), rt, Nb.Parts.edits(ps))), Nb.Parts.linked(rt, ps), ({==}, ({==}, ({==}, ({==}, {==})))))

# FACT: the program of the homes ps is one step from nothing
def parts(+rt: Ob.Obj, +ps: List<&2, Nb.Part>) -> {Nb.Parts.linked(rt, ps) == Lk.Step.linked(Lk.Step.on(Lk.Linked.empty(), Lk.Linked.edited(Lk.Linked.empty(), rt, Nb.Parts.edits(ps)), Nb.Parts.edits(ps), Lk.Pages.depth())) : Lk.Linked}:
  Equal.trans(Lk.Linked, Nb.Parts.linked(rt, ps), Lk.Step.linked(Lk.Linked.step(Lk.Linked.empty(), rt, Nb.Parts.edits(ps))),
    Lk.Step.linked(Lk.Step.on(Lk.Linked.empty(), Lk.Linked.edited(Lk.Linked.empty(), rt, Nb.Parts.edits(ps)), Nb.Parts.edits(ps), Lk.Pages.depth())),
    Equal.sym(Lk.Linked, Lk.Step.linked(Lk.Linked.step(Lk.Linked.empty(), rt, Nb.Parts.edits(ps))), Nb.Parts.linked(rt, ps), parts.same(rt, ps)),
    Equal.cong(Lk.Step, Lk.Linked, s => Lk.Step.linked(s), Lk.Linked.step(Lk.Linked.empty(), rt, Nb.Parts.edits(ps)), Lk.Step.on(Lk.Linked.empty(), Lk.Linked.edited(Lk.Linked.empty(), rt, Nb.Parts.edits(ps)), Nb.Parts.edits(ps), Lk.Pages.depth()),
      step.on(Lk.Linked.empty(), rt, Nb.Parts.edits(ps), empty.starts(rt, Nb.Parts.edits(ps)), empty.keeps(Lk.Linked.edited(Lk.Linked.empty(), rt, Nb.Parts.edits(ps)), Nb.Parts.edits(ps), Lk.Pages.depth()))))
