# The engine: each turn is one step
# =================================
#
# From the program before it, or from nothing (all_on.bend, Way).

import Base
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Wasm/Object/impl.bend as Ob
import ../../../Compiler/Wasm/Link/impl.bend as Lk
import ../../../Compiler/Wasm/Link/proofs/num_reg.bend as G
import ../../../Compiler/Wasm/Link/proofs/num_made.bend as Mk
import ./turns.bend as Tn
import ./laws.bend as La
import ./turn_homes.bend as Th
import ./all_on.bend as On
import ../../../Shared/proofs/split.bend as By

def new.of(+s: Lk.Step, +l: Lk.Linked, +m: Lk.Linked, +rt: Ob.Obj, +deep: Nat, +g: G.Reg(), el: {l == Lk.Step.linked(s) : Lk.Linked}, e: {s == Mk.Anew(m, deep) : Lk.Step}, run: {Lk.Linked.runtime(m) == rt : Ob.Obj}, h: {G.Reg.edits(Mk.Again(m), Nil{}) == g : G.Reg()}) -> On.New(deep, g, rt, l):
  (Mk.Again(m), (Equal.trans(Lk.Linked, l, Lk.Step.linked(s), On.On(Lk.Linked.empty(), rt, Mk.Again(m), deep), el,
    Equal.trans(Lk.Linked, Lk.Step.linked(s), Lk.Step.linked(Mk.Anew(m, deep)), On.On(Lk.Linked.empty(), rt, Mk.Again(m), deep), Equal.cong(Lk.Step, Lk.Linked, x => Lk.Step.linked(x), s, Mk.Anew(m, deep), e), (%run : {Lk.Step.linked(Mk.Anew(m, deep)) == On.On(Lk.Linked.empty(), _, Mk.Again(m), deep) : Lk.Linked}; {==}))), (Th.anew.fair(m), h)))

# The programs of turn_homes.bend are opened one name at a time: the kernel in Lean compares two
# steps as they are written, or goes through all that they compute
def edited.is(+t: Tn.Turn, +ts: Tn.Turns()) -> {Lk.Linked.edited(Tn.Turns.linked(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t)) == Th.Edited(t, ts) : Lk.Linked}:
  {==}

def turn.is(+t: Tn.Turn, +ts: Tn.Turns()) -> {Tn.Turns.linked(Con{t, ts}) == Lk.Step.linked(Lk.Linked.step(Tn.Turns.linked(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t))) : Lk.Linked}:
  {==}

# FACT: each turn is a step from the program before it, or from nothing
def way(+t: Tn.Turn, +ts: Tn.Turns(), +c: La.Comes(t, ts)) ->
  On.Way(Lk.Pages.depth(), Tn.Turns.linked(ts), Tn.Turns.homes(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t), Tn.Turns.linked(Con{t, ts})):
  By.bool.of(Mk.Starts(Tn.Turns.linked(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t)), b => On.Way(Lk.Pages.depth(), Tn.Turns.linked(ts), Tn.Turns.homes(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t), Tn.Turns.linked(Con{t, ts})), +s => By.bool.of(Lk.Step.keeps(Lk.Step.on(Tn.Turns.linked(ts), Lk.Linked.edited(Tn.Turns.linked(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t)), Tn.Turn.edits(t), Lk.Pages.depth())), b2 => On.Way(Lk.Pages.depth(), Tn.Turns.linked(ts), Tn.Turns.homes(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t), Tn.Turns.linked(Con{t, ts})), +k => Inl{(s, Equal.trans(Lk.Linked, Tn.Turns.linked(Con{t, ts}), Lk.Step.linked(Lk.Linked.step(Tn.Turns.linked(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t))), On.On(Tn.Turns.linked(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t), Lk.Pages.depth()), turn.is(t, ts), Equal.cong(Lk.Step, Lk.Linked, x => Lk.Step.linked(x), Lk.Linked.step(Tn.Turns.linked(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t)), Lk.Step.on(Tn.Turns.linked(ts), Lk.Linked.edited(Tn.Turns.linked(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t)), Tn.Turn.edits(t), Lk.Pages.depth()), Mk.step.on(Tn.Turns.linked(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t), s, k))))}, +k => Inr{new.of(Lk.Linked.step(Tn.Turns.linked(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t)), Tn.Turns.linked(Con{t, ts}), Th.Stepped(t, ts, Lk.Pages.depth()), Tn.Turn.runtime(t), Lk.Pages.depth(), Tn.Turns.homes(Con{t, ts}), turn.is(t, ts), (%{{==} : {Lk.Step.linked(Lk.Step.on(Tn.Turns.linked(ts), Th.Edited(t, ts), Tn.Turn.edits(t), Lk.Pages.depth())) == Th.Stepped(t, ts, Lk.Pages.depth()) : Lk.Linked}} : {Lk.Linked.step(Tn.Turns.linked(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t)) == Mk.Anew(_, Lk.Pages.depth()) : Lk.Step}; %edited.is(t, ts) : {Lk.Linked.step(Tn.Turns.linked(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t)) == Mk.Anew(Lk.Step.linked(Lk.Step.on(Tn.Turns.linked(ts), _, Tn.Turn.edits(t), Lk.Pages.depth())), Lk.Pages.depth()) : Lk.Step}; Mk.step.named(Tn.Turns.linked(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t), s, k)), On.runtime(Tn.Turns.linked(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t), Lk.Pages.depth()), Th.again.stepped(t, ts, c, Lk.Pages.depth()))}), +s => Inr{new.of(Lk.Linked.step(Tn.Turns.linked(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t)), Tn.Turns.linked(Con{t, ts}), Th.Edited(t, ts), Tn.Turn.runtime(t), Lk.Pages.depth(), Tn.Turns.homes(Con{t, ts}), turn.is(t, ts), (%edited.is(t, ts) : {Lk.Linked.step(Tn.Turns.linked(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t)) == Mk.Anew(_, Lk.Pages.depth()) : Lk.Step}; Mk.step.new(Tn.Turns.linked(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t), s)), Th.edited.runtime(Tn.Turns.linked(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t)), Th.again.edited(t, ts, c))})
