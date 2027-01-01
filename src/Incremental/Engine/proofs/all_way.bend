# The engine: each turn is one step
# =================================
#
# From the program before it, or from nothing (all_on.bend, Way).

import Base
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ../../../Targets/shared/proofs/registry.bend as G
import ../../../Targets/Wasm/Link/proofs/num_made.bend as Mk
import ./turns.bend as Tn
import ./laws.bend as La
import ./link_laws.bend as Li
import ./turn_homes.bend as Th
import ./all_on.bend as On
import ../../../Targets/shared/proofs/turns.bend as Tu
import ../../../Targets/shared/backend.bend as Be

def anew.on(+m: Lk.Linked, +rt: Ob.Obj, +deep: Nat, e: {Lk.Linked.runtime(m) == rt : Ob.Obj}) -> {Lk.Step.linked(Mk.Anew(m, deep)) == On.On(Lk.Linked.empty(), rt, Mk.Again(m), deep) : Lk.Linked}:
  %e : {Lk.Step.linked(Mk.Anew(m, deep)) == On.On(Lk.Linked.empty(), _, Mk.Again(m), deep) : Lk.Linked}
  {==}

def new.of(+s: Lk.Step, +l: Lk.Linked, +m: Lk.Linked, +rt: Ob.Obj, +deep: Nat, +g: G.Reg(Ob.Obj), el: {l == Lk.Step.linked(s) : Lk.Linked}, e: {s == Mk.Anew(m, deep) : Lk.Step}, run: {Lk.Linked.runtime(m) == rt : Ob.Obj}, h: {G.Reg.edits(Ob.Obj, Mk.Again(m), Nil{}) == g : G.Reg(Ob.Obj)}) -> On.New(deep, g, rt, l):
  (Mk.Again(m), (Equal.trans(Lk.Linked, l, Lk.Step.linked(s), On.On(Lk.Linked.empty(), rt, Mk.Again(m), deep), el,
    Equal.trans(Lk.Linked, Lk.Step.linked(s), Lk.Step.linked(Mk.Anew(m, deep)), On.On(Lk.Linked.empty(), rt, Mk.Again(m), deep), Equal.cong(Lk.Step, Lk.Linked, x => Lk.Step.linked(x), s, Mk.Anew(m, deep), e), anew.on(m, rt, deep, run))), (Th.anew.fair(m), h)))

# The three kinds of a turn. Each fact is for any depth: else Bend goes through the pages.
# s: the step; l: its program

def way.on(+t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +deep: Nat, +s: Lk.Step, +l: Lk.Linked, el: {l == Lk.Step.linked(s) : Lk.Linked}, st: {Mk.Starts(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t)) == True{} : Bool},
  e: {s == Lk.Step.on(Tn.Turns.linked(ts), Lk.Linked.edited(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t)), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), deep) : Lk.Step}) -> On.Way(deep, Tn.Turns.linked(ts), Tn.Turns.homes(Ob.Obj, Ob.Obj, ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), l):
  Inl{(st, Equal.trans(Lk.Linked, l, Lk.Step.linked(s), On.On(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), deep), el, Equal.cong(Lk.Step, Lk.Linked, x => Lk.Step.linked(x), s, Lk.Step.on(Tn.Turns.linked(ts), Lk.Linked.edited(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t)), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), deep), e)))}

# The programs of turn_homes.bend are opened one name at a time: the kernel in Lean compares two
# steps as they are written, or goes through all that they compute
def edited.is(+t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj)) -> {Lk.Linked.edited(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t)) == Th.Edited(t, ts) : Lk.Linked}:
  {==}

def stepped.is(+t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +deep: Nat) -> {Lk.Step.linked(Lk.Step.on(Tn.Turns.linked(ts), Th.Edited(t, ts), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), deep)) == Th.Stepped(t, ts, deep) : Lk.Linked}:
  {==}

def way.named(+t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +deep: Nat, +s: Lk.Step, +l: Lk.Linked, el: {l == Lk.Step.linked(s) : Lk.Linked}, c: Li.Comes(t, ts),
  e: {s == Mk.Anew(Lk.Step.linked(Lk.Step.on(Tn.Turns.linked(ts), Lk.Linked.edited(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t)), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), deep)), deep) : Lk.Step}) -> On.Way(deep, Tn.Turns.linked(ts), Tn.Turns.homes(Ob.Obj, Ob.Obj, ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), l):
  Inr{new.of(s, l, Th.Stepped(t, ts, deep), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), deep, Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), el, (%stepped.is(t, ts, deep) : {s == Mk.Anew(_, deep) : Lk.Step};
     %edited.is(t, ts) : {s == Mk.Anew(Lk.Step.linked(Lk.Step.on(Tn.Turns.linked(ts), _, Tn.Turn.edits(Ob.Obj, Ob.Obj, t), deep)), deep) : Lk.Step};
     e), On.runtime(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), deep), Th.again.stepped(t, ts, c, deep))}

def way.new(+t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +deep: Nat, +s: Lk.Step, +l: Lk.Linked, el: {l == Lk.Step.linked(s) : Lk.Linked}, c: Li.Comes(t, ts),
  e: {s == Mk.Anew(Lk.Linked.edited(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t)), deep) : Lk.Step}) -> On.Way(deep, Tn.Turns.linked(ts), Tn.Turns.homes(Ob.Obj, Ob.Obj, ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), l):
  Inr{new.of(s, l, Th.Edited(t, ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), deep, Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), el, (%edited.is(t, ts) : {s == Mk.Anew(_, deep) : Lk.Step}; e), Th.edited.runtime(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t)), Th.again.edited(t, ts, c))}

def turn.is(+t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj)) -> {Tn.Turns.linked(Con{t, ts}) == Lk.Step.linked(Lk.Linked.step(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t))) : Lk.Linked}:
  {==}

# whether the names stay, when the layout does
def way.keeps(b: Bool, +t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +c: Li.Comes(t, ts), +s: {Mk.Starts(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t)) == True{} : Bool},
  +k: {Lk.Step.keeps(Lk.Step.on(Tn.Turns.linked(ts), Lk.Linked.edited(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t)), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), Lk.Pages.depth())) == b : Bool}) ->
  On.Way(Lk.Pages.depth(), Tn.Turns.linked(ts), Tn.Turns.homes(Ob.Obj, Ob.Obj, ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), Tn.Turns.linked(Con{t, ts})):
  match b:
    case True{}:
      way.on(t, ts, Lk.Pages.depth(), Lk.Linked.step(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t)), Tn.Turns.linked(Con{t, ts}), turn.is(t, ts), s, Mk.step.on(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), s, k))
    case False{}:
      way.named(t, ts, Lk.Pages.depth(), Lk.Linked.step(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t)), Tn.Turns.linked(Con{t, ts}), turn.is(t, ts), c, Mk.step.named(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), s, k))

def way.starts(b: Bool, +t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +c: Li.Comes(t, ts), +s: {Mk.Starts(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t)) == b : Bool}) ->
  On.Way(Lk.Pages.depth(), Tn.Turns.linked(ts), Tn.Turns.homes(Ob.Obj, Ob.Obj, ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), Tn.Turns.linked(Con{t, ts})):
  match b:
    case True{}:
      way.keeps(Lk.Step.keeps(Lk.Step.on(Tn.Turns.linked(ts), Lk.Linked.edited(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t)), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), Lk.Pages.depth())), t, ts, c, s, {==})
    case False{}:
      way.new(t, ts, Lk.Pages.depth(), Lk.Linked.step(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t)), Tn.Turns.linked(Con{t, ts}), turn.is(t, ts), c, Mk.step.new(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), s))

# FACT: each turn is a step from the program before it, or from nothing
def way(+t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +c: Li.Comes(t, ts)) ->
  On.Way(Lk.Pages.depth(), Tn.Turns.linked(ts), Tn.Turns.homes(Ob.Obj, Ob.Obj, ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), Tn.Turns.linked(Con{t, ts})):
  way.starts(Mk.Starts(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t)), t, ts, c, {==})
