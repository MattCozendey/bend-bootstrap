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
import ../../../Compiler/Wasm/Link/proofs/num_again.bend as Num
import ../../../Compiler/Wasm/Link/proofs/num_edit.bend as Num2
import ./prog_test.bend as Pro

def new.of(+s: Lk.Step, +l: Lk.Linked, +m: Lk.Linked, +rt: Ob.Obj, +deep: Nat, +g: G.Reg(), el: {l == Lk.Step.linked(s) : Lk.Linked}, e: {s == Mk.Anew(m, deep) : Lk.Step}, run: {Lk.Linked.runtime(m) == rt : Ob.Obj}, h: {G.Reg.edits(Mk.Again(m), Nil{}) == g : G.Reg()}) -> On.New(deep, g, rt, l):
  -t1 = On.On(Lk.Linked.empty(), rt, Mk.Again(m), deep)
  (Mk.Again(m), (Equal.trans(Lk.Linked, l, Lk.Step.linked(s), t1, el,
    Equal.trans(Lk.Linked, Lk.Step.linked(s), Lk.Step.linked(Mk.Anew(m, deep)), t1, (%e : {Lk.Step.linked(s) == Lk.Step.linked(_) : Lk.Linked}; {==}), (%run : {Lk.Step.linked(Mk.Anew(m, deep)) == On.On(Lk.Linked.empty(), _, Mk.Again(m), deep) : Lk.Linked}; {==}))), ((%Num.again.is(m) : Num2.Fair(_, Nil{}); Num.again.fair(Lk.Linked.members(m))), h)))

# The programs of turn_homes.bend are opened one name at a time: the kernel in Lean compares two
# steps as they are written, or goes through all that they compute
def edited.is(+t: Tn.Turn, +ts: Tn.Turns()) -> {Tn.edited.linked(ts, t) == Th.Edited(t, ts) : Lk.Linked}:
  {==}

def turn.is(+t: Tn.Turn, +ts: Tn.Turns()) -> {Tn.Turns.linked(Con{t, ts}) == Lk.Step.linked(Tn.step.linked(ts, t)) : Lk.Linked}:
  {==}

# FACT: each turn is a step from the program before it, or from nothing
def way(+t: Tn.Turn, +ts: Tn.Turns(), +c: La.Comes(t, ts)) ->
  On.Way(Lk.Pages.depth(), Tn.Turns.linked(ts), Tn.Turns.homes(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t), Tn.Turns.linked(Con{t, ts})):
  +t8 = Th.Edited(t, ts)
  +t6 = Tn.step.linked(ts, t)
  +t5 = Th.Stepped(t, ts, Lk.Pages.depth())
  +t4 = Tn.Turns.linked(Con{t, ts})
  +t3 = Tn.Turn.edits(t)
  +t2 = Tn.Turn.runtime(t)
  +t1 = Tn.Turns.linked(ts)
  -t7 = On.Way(Lk.Pages.depth(), t1, Tn.Turns.homes(ts), t2, t3, t4)
  By.bool.of(Mk.Starts(t1, t2, t3), b => t7, +s => By.bool.of(Lk.Step.keeps(Lk.Step.on(t1, Tn.edited.linked(ts, t), t3, Lk.Pages.depth())), b2 => t7, +k => Inl{(s, (%Mk.step.on(t1, t2, t3, s, k) : {t4 == Lk.Step.linked(_) : Lk.Linked}; turn.is(t, ts)))}, k => Inr{new.of(t6, t4, t5, t2, Lk.Pages.depth(), Tn.Turns.homes(Con{t, ts}), turn.is(t, ts), (%{{==} : {Lk.Step.linked(Lk.Step.on(t1, t8, t3, Lk.Pages.depth())) == t5 : Lk.Linked}} : {t6 == Mk.Anew(_, Lk.Pages.depth()) : Lk.Step}; %edited.is(t, ts) : {t6 == Mk.Anew(Lk.Step.linked(Lk.Step.on(t1, _, t3, Lk.Pages.depth())), Lk.Pages.depth()) : Lk.Step}; Mk.step.named(t1, t2, t3, s, k)), On.runtime(t1, t2, t3, Lk.Pages.depth()), Num.homes.same(~Th.Ctx(), ~Th.Ctx.stepped, ~Th.Ctx.homes, ~Th.stepped.same, ~Th.stepped.back, (t, (ts, (c, Lk.Pages.depth()))), Th.anew.is(t5), Pro.turns.is(Con{t, ts}), Th.anew.homed(t5), Th.comes.homed(t, ts, c)))}), s => Inr{new.of(t6, t4, t8, t2, Lk.Pages.depth(), Tn.Turns.homes(Con{t, ts}), turn.is(t, ts), (%edited.is(t, ts) : {t6 == Mk.Anew(_, Lk.Pages.depth()) : Lk.Step}; Mk.step.new(t1, t2, t3, s)), Th.edited.runtime(t1, t2, t3), Num.homes.same(~Th.Ctx(), ~Th.Ctx.edited, ~Th.Ctx.homes, ~Th.edited.same, ~Th.edited.back, (t, (ts, (c, 0n))), Th.anew.is(t8), Pro.turns.is(Con{t, ts}), Th.anew.homed(t8), Th.comes.homed(t, ts, c)))})
