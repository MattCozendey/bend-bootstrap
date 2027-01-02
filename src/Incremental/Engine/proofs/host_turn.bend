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

# the changes of the pages in a step from o
def Cs(+o: Lk.Linked, +rt: Ob.Obj, +es: List<&2, Lk.Edit>, +deep: Nat) -> Lk.Changes:
  Lk.Pages.changes(Lk.Linked.pages(o), Lk.Linked.width(o), Lk.Linked.width(Lk.Linked.edited(o, rt, es)), Lk.Edits.cuts(es), Lk.Edits.sets(es), deep)

# the functions that got a number in it
def Ps(+o: Lk.Linked, +rt: Ob.Obj, +es: List<&2, Lk.Edit>, +deep: Nat) -> List<&2, Lk.Put>:
  +cs = Cs(o, rt, es, deep)
  Lk.Linked.puts(o, Lk.Linked.with(Lk.Linked.edited(o, rt, es), Lk.Linked.pages(o), cs, deep), cs, deep)

def on.is(+o: Lk.Linked, +rt: Ob.Obj, +es: List<&2, Lk.Edit>, +deep: Nat) ->
  {Lk.Step{o, Lk.Linked.numbered(Lk.Linked.with(Lk.Linked.edited(o, rt, es), Lk.Linked.pages(o), Cs(o, rt, es, deep), deep), Ps(o, rt, es, deep)), es, Ps(o, rt, es, deep), Cs(o, rt, es, deep)} == Lk.Step.on(o, Lk.Linked.edited(o, rt, es), es, deep) : Lk.Step}:
  {==}

def on.linked(+o: Lk.Linked, +rt: Ob.Obj, +es: List<&2, Lk.Edit>, +deep: Nat) -> {Lk.Linked.numbered(Lk.Linked.with(Lk.Linked.edited(o, rt, es), Lk.Linked.pages(o), Cs(o, rt, es, deep), deep), Ps(o, rt, es, deep)) == Lk.Step.linked(Lk.Step.on(o, Lk.Linked.edited(o, rt, es), es, deep)) : Lk.Linked}:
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
  {Lk.Linked.step(Tn.Turns.linked(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t)) == Lk.Step.on(o, Lk.Linked.edited(o, rt, es), es, deep) : Lk.Step}

# from the program before it, and the names stay
def Kept(+deep: Nat, +t: Tn.Turn, +ts: Tn.Turns()) -> Data:
  K.P2({Mk.Starts(Tn.Turns.linked(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t)) == True{} : Bool}, K.P2({Lk.Step.keeps(Lk.Step.on(Tn.Turns.linked(ts), Lk.Linked.edited(Tn.Turns.linked(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t)), Tn.Turn.edits(t), deep)) == True{} : Bool}, Goes(deep, t, ts, Tn.Turns.linked(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t))))

# from nothing, with the homes of the program m
def Made(+deep: Nat, +t: Tn.Turn, +ts: Tn.Turns()) -> Data:
  Sigma<&2, &2, Lk.Linked, m => Goes(deep, t, ts, Lk.Linked.empty(), Lk.Linked.runtime(m), Mk.Again(m))>

def Case(+deep: Nat, +t: Tn.Turn, +ts: Tn.Turns()) -> Data:
  Either<&2, &2, Kept(deep, t, ts), Made(deep, t, ts)>

def made(+deep: Nat, +ed: Is(deep), +t: Tn.Turn, +ts: Tn.Turns(), +m: Lk.Linked, e: {Lk.Linked.step(Tn.Turns.linked(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t)) == Mk.Anew(m, Lk.Pages.depth()) : Lk.Step}) -> Case(deep, t, ts):
  Inr{(m, (%ed : {Lk.Linked.step(Tn.Turns.linked(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t)) == Mk.Anew(m, _) : Lk.Step}; e))}

# FACT
def cases(+deep: Nat, +ed: Is(deep), +t: Tn.Turn, +ts: Tn.Turns()) -> Case(deep, t, ts):
  By.bool.of(Mk.Starts(Tn.Turns.linked(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t)), b => Case(deep, t, ts), +e => By.bool.of(Lk.Step.keeps(Lk.Step.on(Tn.Turns.linked(ts), Lk.Linked.edited(Tn.Turns.linked(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t)), Tn.Turn.edits(t), Lk.Pages.depth())), k => Case(deep, t, ts), +e2 => Inl{(e, ((%ed : {Lk.Step.keeps(Lk.Step.on(Tn.Turns.linked(ts), Lk.Linked.edited(Tn.Turns.linked(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t)), Tn.Turn.edits(t), _)) == True{} : Bool}; e2), (%ed : {Lk.Linked.step(Tn.Turns.linked(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t)) == Lk.Step.on(Tn.Turns.linked(ts), Lk.Linked.edited(Tn.Turns.linked(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t)), Tn.Turn.edits(t), _) : Lk.Step}; Mk.step.on(Tn.Turns.linked(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t), e, e2))))}, e2 => made(deep, ed, t, ts, Lk.Step.linked(Lk.Step.on(Tn.Turns.linked(ts), Lk.Linked.edited(Tn.Turns.linked(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t)), Tn.Turn.edits(t), Lk.Pages.depth())), Mk.step.named(Tn.Turns.linked(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t), e, e2))), +e => made(deep, ed, t, ts, Lk.Linked.edited(Tn.Turns.linked(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t)), Mk.step.new(Tn.Turns.linked(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t), e)))

# the homes that go out
def Hs(+t: Tn.Turn, +ts: Tn.Turns()) -> Fn.Homes():
  En.Step.homes(Lk.Linked.step(Tn.Turns.linked(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t)), Tn.Turn.users(t), Tn.Turn.odd(t))

def now.is(+t: Tn.Turn, +ts: Tn.Turns()) -> {Lk.Step.linked(Lk.Linked.step(Tn.Turns.linked(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t))) == Tn.Turns.linked(Con{t, ts}) : Lk.Linked}:
  {==}

# FACT: the patches of a turn
def patches.of(+deep: Nat, +ed: Is(deep), +t: Tn.Turn, +ts: Tn.Turns(), +o: Lk.Linked, +rt: Ob.Obj, +es: List<&2, Lk.Edit>, g: Goes(deep, t, ts, o, rt, es)) -> {Tn.Turn.patches(t, ts) == St.Sent(deep, o, Tn.Turns.linked(Con{t, ts}), Cs(o, rt, es, deep), Hs(t, ts)) : A.Patches()}:
  %{{==} : {Lk.Step.patches(Lk.Linked.step(Tn.Turns.linked(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t)), Hs(t, ts)) == Tn.Turn.patches(t, ts) : A.Patches()}} : {_ == St.Sent(deep, o, Tn.Turns.linked(Con{t, ts}), Cs(o, rt, es, deep), Hs(t, ts)) : A.Patches()}
  %now.is(t, ts) : {Lk.Step.patches(Lk.Linked.step(Tn.Turns.linked(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t)), Hs(t, ts)) == St.Sent(deep, o, _, Cs(o, rt, es, deep), Hs(t, ts)) : A.Patches()}
  %Equal.sym(Lk.Step, Lk.Linked.step(Tn.Turns.linked(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t)), Lk.Step.on(o, Lk.Linked.edited(o, rt, es), es, deep), g) : {Lk.Step.patches(_, Hs(t, ts)) == St.Sent(deep, o, Lk.Step.linked(_), Cs(o, rt, es, deep), Hs(t, ts)) : A.Patches()}
  %on.linked(o, rt, es, deep) : {Lk.Step.patches(Lk.Step.on(o, Lk.Linked.edited(o, rt, es), es, deep), Hs(t, ts)) == St.Sent(deep, o, _, Cs(o, rt, es, deep), Hs(t, ts)) : A.Patches()}
  %on.is(o, rt, es, deep) : {Lk.Step.patches(_, Hs(t, ts)) == St.Sent(deep, o, Lk.Linked.numbered(Lk.Linked.with(Lk.Linked.edited(o, rt, es), Lk.Linked.pages(o), Cs(o, rt, es, deep), deep), Ps(o, rt, es, deep)), Cs(o, rt, es, deep), Hs(t, ts)) : A.Patches()}
  %ed : {Lk.Step.patches(Lk.Step{o, Lk.Linked.numbered(Lk.Linked.with(Lk.Linked.edited(o, rt, es), Lk.Linked.pages(o), Cs(o, rt, es, deep), deep), Ps(o, rt, es, deep)), es, Ps(o, rt, es, deep), Cs(o, rt, es, deep)}, Hs(t, ts)) == St.Sent(_, o, Lk.Linked.numbered(Lk.Linked.with(Lk.Linked.edited(o, rt, es), Lk.Linked.pages(o), Cs(o, rt, es, deep), deep), Ps(o, rt, es, deep)), Cs(o, rt, es, deep), Hs(t, ts)) : A.Patches()}
  St.patches.is(o, Lk.Linked.numbered(Lk.Linked.with(Lk.Linked.edited(o, rt, es), Lk.Linked.pages(o), Cs(o, rt, es, deep), deep), Ps(o, rt, es, deep)), es, Ps(o, rt, es, deep), Cs(o, rt, es, deep), Hs(t, ts))

# FACT: the pages after it
def changed.of(+deep: Nat, +t: Tn.Turn, +ts: Tn.Turns(), +o: Lk.Linked, +rt: Ob.Obj, +es: List<&2, Lk.Edit>, g: Goes(deep, t, ts, o, rt, es)) -> St.Changed(deep, o, Tn.Turns.linked(Con{t, ts}), Cs(o, rt, es, deep)):
  %now.is(t, ts) : St.Changed(deep, o, _, Cs(o, rt, es, deep))
  %Equal.sym(Lk.Step, Lk.Linked.step(Tn.Turns.linked(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t)), Lk.Step.on(o, Lk.Linked.edited(o, rt, es), es, deep), g) : St.Changed(deep, o, Lk.Step.linked(_), Cs(o, rt, es, deep))
  %on.linked(o, rt, es, deep) : St.Changed(deep, o, _, Cs(o, rt, es, deep))
  {\{Lk.Linked: _ => _ => _ => _ => _ => {==}; \{}} : @o2: Lk.Linked -> St.Changed(deep, o2, Lk.Linked.numbered(Lk.Linked.with(Lk.Linked.edited(o2, rt, es), Lk.Linked.pages(o2), Cs(o, rt, es, deep), deep), Ps(o, rt, es, deep)), Cs(o, rt, es, deep))}(o)
