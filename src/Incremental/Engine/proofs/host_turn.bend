# The host: the step of a turn
# ============================
#
# The step of a turn starts from the program before it, when the layout and the names stay,
# or from nothing (cases). In both cases the host gets the patches Sent (patches.of), and the
# pages of the new program are the old ones after some changes (changed.of).

import Base
import ../../../Compiler/Wasm/Object/impl.bend as Ob
import ../../../Compiler/Wasm/Link/impl.bend as Lk
import ../../../Compiler/Wasm/Link/proofs/num_made.bend as Mk
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as En
import ./turns.bend as Tn
import ./host_at.bend as A
import ./host_fns.bend as Fn
import ./host_step.bend as St
import ../../../Shared/proofs/split.bend as By
import ./host_looks.bend as Hos

# the changes of the pages in a step from o
def Cs(+o: Lk.Linked, +rt: Ob.Obj, +es: List<&2, Lk.Edit>, +deep: Nat) -> Lk.Changes:
  Lk.Pages.changes(Lk.Linked.pages(o), Lk.Linked.width(o), Lk.Linked.width(Lk.Linked.edited(o, rt, es)), Lk.Edits.cuts(es), Lk.Edits.sets(es), deep)

# the functions that got a number in it
def Ps(+o: Lk.Linked, +rt: Ob.Obj, +es: List<&2, Lk.Edit>, +deep: Nat) -> List<&2, Lk.Put>:
  +cs = Cs(o, rt, es, deep)
  Lk.Linked.puts(o, Lk.Linked.with(Lk.Linked.edited(o, rt, es), Lk.Linked.pages(o), cs, deep), cs, deep)

def numbered.with(+o: Lk.Linked, +rt: Ob.Obj, +es: List<&2, Lk.Edit>, +deep: Nat) -> Lk.Linked:
  Lk.Linked.numbered(Lk.Linked.with(Lk.Linked.edited(o, rt, es), Lk.Linked.pages(o), Cs(o, rt, es, deep), deep), Ps(o, rt, es, deep))


def on.is(+o: Lk.Linked, +rt: Ob.Obj, +es: List<&2, Lk.Edit>, +deep: Nat) ->
  {Lk.Step{o, numbered.with(o, rt, es, deep), es, Ps(o, rt, es, deep), Cs(o, rt, es, deep)} == Lk.Step.on(o, Lk.Linked.edited(o, rt, es), es, deep) : Lk.Step}:
  {==}

def on.linked(+o: Lk.Linked, +rt: Ob.Obj, +es: List<&2, Lk.Edit>, +deep: Nat) -> {numbered.with(o, rt, es, deep) == Lk.Step.linked(Lk.Step.on(o, Lk.Linked.edited(o, rt, es), es, deep)) : Lk.Linked}:
  {==}

# The two cases
# -------------
#
# Bend goes through a tree of 2^21 pages when it unfolds a def with the depth in it. So here
# the depth is deep, a variable that is equal to it.

def Is(+deep: Nat) -> Data:
  {Lk.Pages.depth() == deep : Nat}

# the step of the turn t starts from o
def Goes(+deep: Nat, +t: Tn.Turn, +ts: Tn.Turns(), +o: Lk.Linked, +rt: Ob.Obj, +es: List<&2, Lk.Edit>) -> Data:
  {Tn.step.linked(ts, t) == Lk.Step.on(o, Lk.Linked.edited(o, rt, es), es, deep) : Lk.Step}

# from the program before it, and the names stay
def Kept(+deep: Nat, +t: Tn.Turn, +ts: Tn.Turns()) -> Data:
  K.P2(K.Yes(Mk.Starts(Tn.Turns.linked(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t))), K.P2(K.Yes(Lk.Step.keeps(Lk.Step.on(Tn.Turns.linked(ts), Tn.edited.linked(ts, t), Tn.Turn.edits(t), deep))), Goes(deep, t, ts, Tn.Turns.linked(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t))))

# from nothing, with the homes of the program m
def Made(+deep: Nat, +t: Tn.Turn, +ts: Tn.Turns()) -> Data:
  Sigma<&2, &2, Lk.Linked, m => Goes(deep, t, ts, Lk.Linked.empty(), Lk.Linked.runtime(m), Mk.Again(m))>

def Case(+deep: Nat, +t: Tn.Turn, +ts: Tn.Turns()) -> Data:
  Either<&2, &2, Kept(deep, t, ts), Made(deep, t, ts)>

def made(+deep: Nat, +ed: Is(deep), +t: Tn.Turn, +ts: Tn.Turns(), +m: Lk.Linked, e: {Tn.step.linked(ts, t) == Mk.Anew(m, Lk.Pages.depth()) : Lk.Step}) -> Case(deep, t, ts):
  Inr{(m, (%ed : {Tn.step.linked(ts, t) == Mk.Anew(m, _) : Lk.Step}; e))}

# FACT
def cases(+deep: Nat, +ed: Is(deep), +t: Tn.Turn, +ts: Tn.Turns()) -> Case(deep, t, ts):
  +t4 = Tn.Turn.runtime(t)
  +t3 = Tn.edited.linked(ts, t)
  +t2 = Tn.Turn.edits(t)
  +t1 = Tn.Turns.linked(ts)
  +t5 = Lk.Step.on(t1, t3, t2, Lk.Pages.depth())
  By.bool.of(Mk.Starts(t1, t4, t2), b => Case(deep, t, ts), +e => By.bool.of(Lk.Step.keeps(t5), k => Case(deep, t, ts), +e2 => Inl{(e, ((%ed : K.Yes(Lk.Step.keeps(Lk.Step.on(t1, t3, t2, _))); e2), (%ed : {Tn.step.linked(ts, t) == Lk.Step.on(t1, t3, t2, _) : Lk.Step}; Mk.step.on(t1, t4, t2, e, e2))))}, e2 => made(deep, ed, t, ts, Lk.Step.linked(t5), Mk.step.named(t1, t4, t2, e, e2))), e => made(deep, ed, t, ts, t3, Mk.step.new(t1, t4, t2, e)))

# the homes that go out
def Hs(+t: Tn.Turn, +ts: Tn.Turns()) -> Fn.Homes():
  En.Step.homes(Tn.step.linked(ts, t), Tn.Turn.users(t), Tn.Turn.odd(t))

def now.is(+t: Tn.Turn, +ts: Tn.Turns()) -> {Lk.Step.linked(Tn.step.linked(ts, t)) == Tn.Turns.linked(Con{t, ts}) : Lk.Linked}:
  {==}

# FACT: the patches of a turn
def patches.of(+deep: Nat, +ed: Is(deep), +t: Tn.Turn, +ts: Tn.Turns(), +o: Lk.Linked, +rt: Ob.Obj, +es: List<&2, Lk.Edit>, g: Goes(deep, t, ts, o, rt, es)) -> {Tn.Turn.patches(t, ts) == St.Sent(deep, o, Tn.Turns.linked(Con{t, ts}), Cs(o, rt, es, deep), Hs(t, ts)) : A.Patches()}:
  -t4 = Lk.Step.patches(Tn.step.linked(ts, t), Hs(t, ts))
  -t3 = Lk.Step.on(o, Lk.Linked.edited(o, rt, es), es, deep)
  +t2 = numbered.with(o, rt, es, deep)
  +t1 = Cs(o, rt, es, deep)
  %{{==} : {t4 == Tn.Turn.patches(t, ts) : A.Patches()}} : {_ == St.Sent(deep, o, Tn.Turns.linked(Con{t, ts}), t1, Hs(t, ts)) : A.Patches()}
  %now.is(t, ts) : {t4 == St.Sent(deep, o, _, t1, Hs(t, ts)) : A.Patches()}
  %Equal.sym(Lk.Step, Tn.step.linked(ts, t), t3, g) : {Lk.Step.patches(_, Hs(t, ts)) == St.Sent(deep, o, Lk.Step.linked(_), t1, Hs(t, ts)) : A.Patches()}
  %on.linked(o, rt, es, deep) : {Lk.Step.patches(t3, Hs(t, ts)) == St.Sent(deep, o, _, t1, Hs(t, ts)) : A.Patches()}
  %on.is(o, rt, es, deep) : {Lk.Step.patches(_, Hs(t, ts)) == St.Sent(deep, o, t2, t1, Hs(t, ts)) : A.Patches()}
  %ed : {Lk.Step.patches(Lk.Step{o, t2, es, Ps(o, rt, es, deep), t1}, Hs(t, ts)) == St.Sent(_, o, t2, t1, Hs(t, ts)) : A.Patches()}
  +t12 = Lk.Linked.naming(t2)
  Equal.cong(A.Patches(), A.Patches(), x => St.Heads(t2, St.Starts(o, t2, x)), Lk.Part.patch(St.Old.starts(o), Lk.Linked.first(t2), t12, Lk.Pages.patches(Lk.Pages.depth(), Lk.Linked.pages(o), Lk.Linked.pages(t2), t1, 0, Lk.Linked.layout(t2), t12, Lk.Part.patch(Lk.Part.old(Lk.Linked.over(o), Lk.Linked.over(t2)), Lk.Linked.over(t2), t12, St.Fns(o, t2, Hs(t, ts))))), St.Low(Lk.Pages.depth(), o, t2, t1, Hs(t, ts)), (+q = Lk.Linked.over(t2); (%Hos.tree.walk(Lk.Pages.depth(), Lk.Linked.pages(o), Lk.Linked.pages(t2), t1, 0, Lk.Linked.layout(t2), t12, [Hos.Look.at{Lk.Part.old(Lk.Linked.over(o), q), q}], St.Fns(o, t2, Hs(t, ts))) : {Lk.Part.patch(St.Old.starts(o), Lk.Linked.first(t2), t12, Lk.Pages.patches(Lk.Pages.depth(), Lk.Linked.pages(o), Lk.Linked.pages(t2), t1, 0, Lk.Linked.layout(t2), t12, Hos.Walk([Hos.Look.at{Lk.Part.old(Lk.Linked.over(o), q), q}], t12, St.Fns(o, t2, Hs(t, ts))))) == Lk.Part.patch(St.Old.starts(o), Lk.Linked.first(t2), t12, _) : A.Patches()}; {==})))

# FACT: the pages after it
def changed.of(+deep: Nat, +t: Tn.Turn, +ts: Tn.Turns(), +o: Lk.Linked, +rt: Ob.Obj, +es: List<&2, Lk.Edit>, g: Goes(deep, t, ts, o, rt, es)) -> St.Changed(deep, o, Tn.Turns.linked(Con{t, ts}), Cs(o, rt, es, deep)):
  -t1 = Cs(o, rt, es, deep)
  %now.is(t, ts) : St.Changed(deep, o, _, t1)
  %Equal.sym(Lk.Step, Tn.step.linked(ts, t), Lk.Step.on(o, Lk.Linked.edited(o, rt, es), es, deep), g) : St.Changed(deep, o, Lk.Step.linked(_), t1)
  %on.linked(o, rt, es, deep) : St.Changed(deep, o, _, t1)
  {\{Lk.Linked: _ => _ => _ => _ => _ => {==}; \{}} : @o2: Lk.Linked -> St.Changed(deep, o2, Lk.Linked.numbered(Lk.Linked.with(Lk.Linked.edited(o2, rt, es), Lk.Linked.pages(o2), t1, deep), Ps(o, rt, es, deep)), t1)}(o)
