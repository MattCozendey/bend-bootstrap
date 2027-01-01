# The host: the step of a turn
# ============================
#
# The step of a turn starts from the program before it, when the layout and the names stay,
# or from nothing (cases). In both cases the host gets the patches Sent (patches.of), and the
# pages of the new program are the old ones after some changes (changed.of).

import Base
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ../../../Targets/Wasm/Link/proofs/num_made.bend as Mk
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as En
import ./turns.bend as Tn
import ./host_at.bend as A
import ./host_fns.bend as Fn
import ./host_step.bend as St
import ../../../Targets/shared/backend.bend as Be
import ../../../Targets/shared/proofs/turns.bend as Tu

# the changes of the pages in a step from o
def Cs(+o: Lk.Linked, +rt: Ob.Obj, +es: List<&2, Be.Edit<Ob.Obj>>, +deep: Nat) -> Lk.Changes:
  Lk.Pages.changes(Lk.Linked.pages(o), Lk.Linked.width(o), Lk.Linked.width(Lk.Linked.edited(o, rt, es)), Lk.Edits.cuts(es), Lk.Edits.sets(es), deep)

# the functions that got a number in it
def Ps(+o: Lk.Linked, +rt: Ob.Obj, +es: List<&2, Be.Edit<Ob.Obj>>, +deep: Nat) -> List<&2, Lk.Put>:
  +cs = Cs(o, rt, es, deep)
  Lk.Linked.puts(o, Lk.Linked.with(Lk.Linked.edited(o, rt, es), Lk.Linked.pages(o), cs, deep), cs, deep)

def on.is(+o: Lk.Linked, +rt: Ob.Obj, +es: List<&2, Be.Edit<Ob.Obj>>, +deep: Nat) ->
  {Lk.Step{o, Lk.Linked.numbered(Lk.Linked.with(Lk.Linked.edited(o, rt, es), Lk.Linked.pages(o), Cs(o, rt, es, deep), deep), Ps(o, rt, es, deep)), es, Ps(o, rt, es, deep), Cs(o, rt, es, deep)} == Lk.Step.on(o, Lk.Linked.edited(o, rt, es), es, deep) : Lk.Step}:
  {==}

def on.linked(+o: Lk.Linked, +rt: Ob.Obj, +es: List<&2, Be.Edit<Ob.Obj>>, +deep: Nat) -> {Lk.Linked.numbered(Lk.Linked.with(Lk.Linked.edited(o, rt, es), Lk.Linked.pages(o), Cs(o, rt, es, deep), deep), Ps(o, rt, es, deep)) == Lk.Step.linked(Lk.Step.on(o, Lk.Linked.edited(o, rt, es), es, deep)) : Lk.Linked}:
  {==}

# the pages of the new program
def with.changed(o: Lk.Linked, +rt: Ob.Obj, +es: List<&2, Be.Edit<Ob.Obj>>, +cs: Lk.Changes, +ps: List<&2, Lk.Put>, +deep: Nat) -> St.Changed(deep, o, Lk.Linked.numbered(Lk.Linked.with(Lk.Linked.edited(o, rt, es), Lk.Linked.pages(o), cs, deep), ps), cs):
  match o:
    case Lk.Linked{_, _, _, _, _}:
      {==}

# FACT: a step in explicit form
def on.changed(+o: Lk.Linked, +rt: Ob.Obj, +es: List<&2, Be.Edit<Ob.Obj>>, +deep: Nat) -> St.Changed(deep, o, Lk.Step.linked(Lk.Step.on(o, Lk.Linked.edited(o, rt, es), es, deep)), Cs(o, rt, es, deep)):
  %on.linked(o, rt, es, deep) : St.Changed(deep, o, _, Cs(o, rt, es, deep))
  with.changed(o, rt, es, Cs(o, rt, es, deep), Ps(o, rt, es, deep), deep)

def on.patches(+o: Lk.Linked, +rt: Ob.Obj, +es: List<&2, Be.Edit<Ob.Obj>>, +deep: Nat, +hs: Fn.Homes(), h: {Lk.Step.patches(Lk.Step{o, Lk.Linked.numbered(Lk.Linked.with(Lk.Linked.edited(o, rt, es), Lk.Linked.pages(o), Cs(o, rt, es, deep), deep), Ps(o, rt, es, deep)), es, Ps(o, rt, es, deep), Cs(o, rt, es, deep)}, hs) ==
  St.Sent(deep, o, Lk.Linked.numbered(Lk.Linked.with(Lk.Linked.edited(o, rt, es), Lk.Linked.pages(o), Cs(o, rt, es, deep), deep), Ps(o, rt, es, deep)), Cs(o, rt, es, deep), hs) : A.Patches()}) ->
  {Lk.Step.patches(Lk.Step.on(o, Lk.Linked.edited(o, rt, es), es, deep), hs) == St.Sent(deep, o, Lk.Step.linked(Lk.Step.on(o, Lk.Linked.edited(o, rt, es), es, deep)), Cs(o, rt, es, deep), hs) : A.Patches()}:
  %on.linked(o, rt, es, deep) : {Lk.Step.patches(Lk.Step.on(o, Lk.Linked.edited(o, rt, es), es, deep), hs) == St.Sent(deep, o, _, Cs(o, rt, es, deep), hs) : A.Patches()}
  %on.is(o, rt, es, deep) : {Lk.Step.patches(_, hs) == St.Sent(deep, o, Lk.Linked.numbered(Lk.Linked.with(Lk.Linked.edited(o, rt, es), Lk.Linked.pages(o), Cs(o, rt, es, deep), deep), Ps(o, rt, es, deep)), Cs(o, rt, es, deep), hs) : A.Patches()}
  h

# The two cases
# -------------
#
# Bend goes through a tree of 2^21 pages when it unfolds a def with the depth in it. So here
# the depth is deep, a variable that is equal to it.

def Is(+deep: Nat) -> Data:
  {Lk.Pages.depth() == deep : Nat}

# the step of the turn t starts from o
def Goes(+deep: Nat, +t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +o: Lk.Linked, +rt: Ob.Obj, +es: List<&2, Be.Edit<Ob.Obj>>) -> Data:
  {Lk.Linked.step(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t)) == Lk.Step.on(o, Lk.Linked.edited(o, rt, es), es, deep) : Lk.Step}

# from the program before it, and the names stay
def Kept(+deep: Nat, +t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj)) -> Data:
  K.P2({Mk.Starts(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t)) == True{} : Bool}, K.P2({Lk.Step.keeps(Lk.Step.on(Tn.Turns.linked(ts), Lk.Linked.edited(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t)), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), deep)) == True{} : Bool}, Goes(deep, t, ts, Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t))))

# from nothing, with the homes of the program m
def Made(+deep: Nat, +t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj)) -> Data:
  Sigma<&2, &2, Lk.Linked, m => Goes(deep, t, ts, Lk.Linked.empty(), Lk.Linked.runtime(m), Mk.Again(m))>

def Case(+deep: Nat, +t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj)) -> Data:
  Either<&2, &2, Kept(deep, t, ts), Made(deep, t, ts)>

def made(+deep: Nat, +ed: Is(deep), +t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +m: Lk.Linked, e: {Lk.Linked.step(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t)) == Mk.Anew(m, Lk.Pages.depth()) : Lk.Step}) -> Case(deep, t, ts):
  Inr{(m, (%ed : {Lk.Linked.step(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t)) == Mk.Anew(m, _) : Lk.Step}; e))}

def kept(+deep: Nat, +ed: Is(deep), +t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +s: {Mk.Starts(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t)) == True{} : Bool}, +e: {Lk.Step.keeps(Lk.Step.on(Tn.Turns.linked(ts), Lk.Linked.edited(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t)), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), Lk.Pages.depth())) == True{} : Bool}) -> Case(deep, t, ts):
  Inl{(s, ((%ed : {Lk.Step.keeps(Lk.Step.on(Tn.Turns.linked(ts), Lk.Linked.edited(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t)), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), _)) == True{} : Bool}; e), (%ed : {Lk.Linked.step(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t)) == Lk.Step.on(Tn.Turns.linked(ts), Lk.Linked.edited(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t)), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), _) : Lk.Step}; Mk.step.on(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), s, e))))}

def cases.keep(k: Bool, +deep: Nat, +ed: Is(deep), +t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +s: {Mk.Starts(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t)) == True{} : Bool}, e: {Lk.Step.keeps(Lk.Step.on(Tn.Turns.linked(ts), Lk.Linked.edited(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t)), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), Lk.Pages.depth())) == k : Bool}) -> Case(deep, t, ts):
  match k:
    case True{}:
      kept(deep, ed, t, ts, s, e)
    case False{}:
      made(deep, ed, t, ts, Lk.Step.linked(Lk.Step.on(Tn.Turns.linked(ts), Lk.Linked.edited(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t)), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), Lk.Pages.depth())), Mk.step.named(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), s, e))

def cases.start(b: Bool, +deep: Nat, +ed: Is(deep), +t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), e: {Mk.Starts(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t)) == b : Bool}) -> Case(deep, t, ts):
  match b:
    case True{}:
      cases.keep(Lk.Step.keeps(Lk.Step.on(Tn.Turns.linked(ts), Lk.Linked.edited(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t)), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), Lk.Pages.depth())), deep, ed, t, ts, e, {==})
    case False{}:
      made(deep, ed, t, ts, Lk.Linked.edited(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t)), Mk.step.new(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), e))

# FACT
def cases(+deep: Nat, +ed: Is(deep), +t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj)) -> Case(deep, t, ts):
  cases.start(Mk.Starts(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t)), deep, ed, t, ts, {==})

# the homes that go out
def Hs(+t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj)) -> Fn.Homes():
  En.Step.homes(Lk.Linked.step(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t)), Tn.Turn.users(Ob.Obj, Ob.Obj, t), Tn.Turn.odd(t))

def now.is(+t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj)) -> {Lk.Step.linked(Lk.Linked.step(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t))) == Tn.Turns.linked(Con{t, ts}) : Lk.Linked}:
  {==}

def turn.patches(+t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj)) -> {Lk.Step.patches(Lk.Linked.step(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t)), Hs(t, ts)) == Tn.Turn.patches(t, ts) : A.Patches()}:
  {==}

# a step in explicit form
def explicit(+deep: Nat, +ed: Is(deep), +o: Lk.Linked, +l: Lk.Linked, +es: List<&2, Be.Edit<Ob.Obj>>, +ps: List<&2, Lk.Put>, +cs: Lk.Changes, +hs: Fn.Homes()) -> {Lk.Step.patches(Lk.Step{o, l, es, ps, cs}, hs) == St.Sent(deep, o, l, cs, hs) : A.Patches()}:
  %ed : {Lk.Step.patches(Lk.Step{o, l, es, ps, cs}, hs) == St.Sent(_, o, l, cs, hs) : A.Patches()}
  St.patches.is(o, l, es, ps, cs, hs)

# the program of the step s from o
def step.sent(+deep: Nat, +ed: Is(deep), +s: Lk.Step, +o: Lk.Linked, +rt: Ob.Obj, +es: List<&2, Be.Edit<Ob.Obj>>, +hs: Fn.Homes(), g: {s == Lk.Step.on(o, Lk.Linked.edited(o, rt, es), es, deep) : Lk.Step}) -> {Lk.Step.patches(s, hs) == St.Sent(deep, o, Lk.Step.linked(s), Cs(o, rt, es, deep), hs) : A.Patches()}:
  %Equal.sym(Lk.Step, s, Lk.Step.on(o, Lk.Linked.edited(o, rt, es), es, deep), g) : {Lk.Step.patches(_, hs) == St.Sent(deep, o, Lk.Step.linked(_), Cs(o, rt, es, deep), hs) : A.Patches()}
  on.patches(o, rt, es, deep, hs, explicit(deep, ed, o, Lk.Linked.numbered(Lk.Linked.with(Lk.Linked.edited(o, rt, es), Lk.Linked.pages(o), Cs(o, rt, es, deep), deep), Ps(o, rt, es, deep)), es, Ps(o, rt, es, deep), Cs(o, rt, es, deep), hs))

def step.changed(+deep: Nat, +s: Lk.Step, +o: Lk.Linked, +rt: Ob.Obj, +es: List<&2, Be.Edit<Ob.Obj>>, g: {s == Lk.Step.on(o, Lk.Linked.edited(o, rt, es), es, deep) : Lk.Step}) -> St.Changed(deep, o, Lk.Step.linked(s), Cs(o, rt, es, deep)):
  %Equal.sym(Lk.Step, s, Lk.Step.on(o, Lk.Linked.edited(o, rt, es), es, deep), g) : St.Changed(deep, o, Lk.Step.linked(_), Cs(o, rt, es, deep))
  on.changed(o, rt, es, deep)

# FACT: the patches of a turn
def patches.of(+deep: Nat, +ed: Is(deep), +t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +o: Lk.Linked, +rt: Ob.Obj, +es: List<&2, Be.Edit<Ob.Obj>>, g: Goes(deep, t, ts, o, rt, es)) -> {Tn.Turn.patches(t, ts) == St.Sent(deep, o, Tn.Turns.linked(Con{t, ts}), Cs(o, rt, es, deep), Hs(t, ts)) : A.Patches()}:
  %turn.patches(t, ts) : {_ == St.Sent(deep, o, Tn.Turns.linked(Con{t, ts}), Cs(o, rt, es, deep), Hs(t, ts)) : A.Patches()}
  %now.is(t, ts) : {Lk.Step.patches(Lk.Linked.step(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t)), Hs(t, ts)) == St.Sent(deep, o, _, Cs(o, rt, es, deep), Hs(t, ts)) : A.Patches()}
  step.sent(deep, ed, Lk.Linked.step(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t)), o, rt, es, Hs(t, ts), g)

# FACT: the pages after it
def changed.of(+deep: Nat, +t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +o: Lk.Linked, +rt: Ob.Obj, +es: List<&2, Be.Edit<Ob.Obj>>, g: Goes(deep, t, ts, o, rt, es)) -> St.Changed(deep, o, Tn.Turns.linked(Con{t, ts}), Cs(o, rt, es, deep)):
  %now.is(t, ts) : St.Changed(deep, o, _, Cs(o, rt, es, deep))
  step.changed(deep, Lk.Linked.step(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t)), o, rt, es, g)
