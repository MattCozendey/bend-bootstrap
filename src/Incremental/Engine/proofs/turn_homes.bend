# The engine: the homes after any turns
# =====================================
#
# After any turns the program has its homes in their order, each once, with their objects
# (part F of laws.bend), also when the linker made it again.

import Base
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ../../../Targets/shared/proofs/registry.bend as G
import ../../../Targets/Wasm/Link/proofs/num_edit.bend as E
import ../../../Targets/Wasm/Link/proofs/num_mem.bend as Me
import ../../../Targets/Wasm/Link/proofs/num_old.bend as Ol
import ../../../Targets/Wasm/Link/proofs/num_made.bend as Mk
import ../../../Targets/Wasm/Link/proofs/num_members.bend as Mb
import ../../../Targets/Wasm/Link/proofs/num_again.bend as Ag
import ../../../Shared/proofs/kit.bend as K
import ./turns.bend as Tn
import ./laws.bend as La
import ./link_laws.bend as Li
import ../../../Targets/shared/backend.bend as Be
import ../../../Targets/shared/proofs/turns.bend as Tu

# Turns that are right
# --------------------

def right.fair(-t: Tn.Turn(Ob.Obj, Ob.Obj), -ts: Tn.Turns(Ob.Obj, Ob.Obj), r: Tn.Right(Con{t, ts})) -> Tu.Fair(Ob.Obj, Tn.Turn.edits(Ob.Obj, Ob.Obj, t), Tn.Turns.homes(Ob.Obj, Ob.Obj, ts)):
  (a, _) = r
  a

def right.fits(-t: Tn.Turn(Ob.Obj, Ob.Obj), -ts: Tn.Turns(Ob.Obj, Ob.Obj), r: Tn.Right(Con{t, ts})) -> {Lk.Linked.fits(Tn.Turns.linked(Con{t, ts})) == True{} : Bool}:
  (_, r1) = r
  (a, _) = r1
  a

def right.rest(-t: Tn.Turn(Ob.Obj, Ob.Obj), -ts: Tn.Turns(Ob.Obj, Ob.Obj), r: Tn.Right(Con{t, ts})) -> Tn.Right(ts):
  (_, r1) = r
  (_, r2) = r1
  (_, a) = r2
  a

def comes.right(-t: Tn.Turn(Ob.Obj, Ob.Obj), -ts: Tn.Turns(Ob.Obj, Ob.Obj), c: Li.Comes(t, ts)) -> Tn.Right(ts):
  (a, _) = c
  a

def comes.fair(-t: Tn.Turn(Ob.Obj, Ob.Obj), -ts: Tn.Turns(Ob.Obj, Ob.Obj), c: Li.Comes(t, ts)) -> Tu.Fair(Ob.Obj, Tn.Turn.edits(Ob.Obj, Ob.Obj, t), Tn.Turns.homes(Ob.Obj, Ob.Obj, ts)):
  (_, a) = c
  a

# FACT: each of the turns comes after those before it
def right.comes(-t: Tn.Turn(Ob.Obj, Ob.Obj), -ts: Tn.Turns(Ob.Obj, Ob.Obj), +r: Tn.Right(Con{t, ts})) -> Li.Comes(t, ts):
  (right.rest(t, ts, r), right.fair(t, ts, r))

# Homes in their order
# --------------------

def turns.is(ts: Tn.Turns(Ob.Obj, Ob.Obj)) -> G.Is(Ob.Obj, Tn.Turns.homes(Ob.Obj, Ob.Obj, ts)):
  match ts:
    case Nil{}:
      Unit{}
    case Con{+t, +rest}:
      G.edits.is(Ob.Obj, Tn.Turn.edits(Ob.Obj, Ob.Obj, t), Tn.Turns.homes(Ob.Obj, Ob.Obj, rest), turns.is(rest))

def next.homed(+t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), f: Tu.Fair(Ob.Obj, Tn.Turn.edits(Ob.Obj, Ob.Obj, t), Tn.Turns.homes(Ob.Obj, Ob.Obj, ts)), h: Ag.Homed(Tn.Turns.homes(Ob.Obj, Ob.Obj, ts))) -> Ag.Homed(Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts})):
  Ag.edits.homed(Tn.Turn.edits(Ob.Obj, Ob.Obj, t), Tn.Turns.homes(Ob.Obj, Ob.Obj, ts), Tn.Turns.homes(Ob.Obj, Ob.Obj, ts), f, h)

def turns.homed(ts: Tn.Turns(Ob.Obj, Ob.Obj), +r: Tn.Right(ts)) -> Ag.Homed(Tn.Turns.homes(Ob.Obj, Ob.Obj, ts)):
  match ts:
    case Nil{}:
      Unit{}
    case Con{+t, +rest}:
      next.homed(t, rest, right.fair(t, rest, r), turns.homed(rest, right.rest(t, rest, r)))

# The runtime
# -----------

def Runs(+s: Lk.Step, +rt: Ob.Obj) -> Data:
  {Lk.Linked.runtime(Lk.Step.linked(s)) == rt : Ob.Obj}

def on.runtime(+o: Lk.Linked, m: Lk.Linked, +es: List<&2, Be.Edit<Ob.Obj>>, +deep: Nat, +rt: Ob.Obj, e: {Lk.Linked.runtime(m) == rt : Ob.Obj}) -> Runs(Lk.Step.on(o, m, es, deep), rt):
  match m:
    case Lk.Linked{_, _, _, _, _}:
      e

def anew.runtime(+m: Lk.Linked, +deep: Nat, +rt: Ob.Obj, e: {Lk.Linked.runtime(m) == rt : Ob.Obj}) -> Runs(Mk.Anew(m, deep), rt):
  on.runtime(Lk.Linked.empty(), Lk.Linked.edited(Lk.Linked.empty(), Lk.Linked.runtime(m), Mk.Again(m)), Mk.Again(m), deep, rt, e)

def if.runtime(b: Bool, +l: Lk.Linked, +m: Lk.Linked, +es: List<&2, Be.Edit<Ob.Obj>>, +deep: Nat, +rt: Ob.Obj, e: {Lk.Linked.runtime(m) == rt : Ob.Obj}) -> Runs(Lk.Step.if(b, l, m, es, deep), rt):
  match b:
    case True{}:
      on.runtime(l, m, es, deep, rt, e)
    case False{}:
      anew.runtime(m, deep, rt, e)

def again.runtime(b: Bool, +s: Lk.Step, +deep: Nat, +rt: Ob.Obj, e: Runs(s, rt)) -> Runs(Lk.Step.again(b, s, deep), rt):
  match b:
    case True{}:
      e
    case False{}:
      anew.runtime(Lk.Step.linked(s), deep, rt, e)

def edited.runtime(o: Lk.Linked, +rt: Ob.Obj, +es: List<&2, Be.Edit<Ob.Obj>>) -> {Lk.Linked.runtime(Lk.Linked.edited(o, rt, es)) == rt : Ob.Obj}:
  match o:
    case Lk.Linked{_, _, _, _, _}:
      {==}

def step.runtime(+l: Lk.Linked, +rt: Ob.Obj, +es: List<&2, Be.Edit<Ob.Obj>>) -> Runs(Lk.Linked.step(l, rt, es), rt):
  +d = Lk.Pages.depth()
  +s = Mk.Tried(l, rt, es, d)
  %Equal.sym(Lk.Step, Lk.Linked.step(l, rt, es), Lk.Step.again(Lk.Step.keeps(s), s, d), Mk.step.is(l, rt, es)) : Runs(_, rt)
  again.runtime(Lk.Step.keeps(s), s, d, rt, if.runtime(Mk.Starts(l, rt, es), l, Lk.Linked.edited(l, rt, es), es, d, rt, edited.runtime(l, rt, es)))

# LAW
def Li.the_turns_runtime(t, ts):
  step.runtime(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t))

# LAW
def Li.the_turns_order(t, ts, comes):
  turns.is(Con{t, ts})

# Objects
# -------

def Its(+l: Lk.Linked, +h: Nt.Home) -> Maybe<&2, Ob.Obj>:
  Me.Its(Lk.Linked.members(l), h)

# a step gives numbers, and no other objects
def on.its(+o: Lk.Linked, m: Lk.Linked, +es: List<&2, Be.Edit<Ob.Obj>>, +deep: Nat, +h: Nt.Home) -> {Its(Lk.Step.linked(Lk.Step.on(o, m, es, deep)), h) == Its(m, h) : Maybe<&2, Ob.Obj>}:
  match m:
    case Lk.Linked{+rt, +ms, +ls, +n, +t}:
      +l = {Lk.Linked{rt, ms, ls, n, t} : Lk.Linked}
      +cs = Lk.Pages.changes(Lk.Linked.pages(o), Lk.Linked.width(o), Lk.Linked.width(l), Lk.Edits.cuts(es), Lk.Edits.sets(es), deep)
      Ag.numbers.obj(Lk.Linked.puts(o, Lk.Linked.with(l, Lk.Linked.pages(o), cs, deep), cs, deep), h, ms)

# the objects after some edits, before the numbers
def edited.its(o: Lk.Linked, +rt: Ob.Obj, +es: List<&2, Be.Edit<Ob.Obj>>, +g: G.Reg(Ob.Obj), +h: Nt.Home, +d: Ol.Def(h), +gi: G.Is(Ob.Obj, g), +fr: Tu.Fair(Ob.Obj, es, g), e: {Its(o, h) == G.Get(Ob.Obj, g, h) : Maybe<&2, Ob.Obj>}) -> {Its(Lk.Linked.edited(o, rt, es), h) == G.Get(Ob.Obj, G.Reg.edits(Ob.Obj, es, g), h) : Maybe<&2, Ob.Obj>}:
  match o:
    case Lk.Linked{_, +ms, _, _, _}:
      Ag.now.obj(es, g, ms, h, d, gi, fr, e)

# a program that is made again has the objects that it had
def anew.its(+m: Lk.Linked, +deep: Nat, +h: Nt.Home, +d: Ol.Def(h)) -> {Its(Lk.Step.linked(Mk.Anew(m, deep)), h) == Its(m, h) : Maybe<&2, Ob.Obj>}:
  +es = Mk.Again(m)
  +ms = Lk.Linked.members(m)
  Equal.trans(Maybe<&2, Ob.Obj>, Its(Lk.Step.linked(Mk.Anew(m, deep)), h), Its(Lk.Linked.edited(Lk.Linked.empty(), Lk.Linked.runtime(m), es), h), Its(m, h), on.its(Lk.Linked.empty(), Lk.Linked.edited(Lk.Linked.empty(), Lk.Linked.runtime(m), es), es, deep, h),
    Equal.trans(Maybe<&2, Ob.Obj>, Its(Lk.Linked.edited(Lk.Linked.empty(), Lk.Linked.runtime(m), es), h), G.Get(Ob.Obj, G.Reg.edits(Ob.Obj, es, Nil{}), h), Its(m, h),
      edited.its(Lk.Linked.empty(), Lk.Linked.runtime(m), es, Nil{}, h, d, Unit{}, (%Ag.again.is(m) : Tu.Fair(Ob.Obj, _, Nil{}); Ag.again.fair(ms)), Mb.empty.obj(h)),
      (%Ag.again.is(m) : {G.Get(Ob.Obj, G.Reg.edits(Ob.Obj, _, Nil{}), h) == Its(m, h) : Maybe<&2, Ob.Obj>}; Ag.again.get(ms, h, d))))

def if.its(b: Bool, +l: Lk.Linked, +m: Lk.Linked, +es: List<&2, Be.Edit<Ob.Obj>>, +deep: Nat, +h: Nt.Home, +d: Ol.Def(h)) -> {Its(Lk.Step.linked(Lk.Step.if(b, l, m, es, deep)), h) == Its(m, h) : Maybe<&2, Ob.Obj>}:
  match b:
    case True{}:
      on.its(l, m, es, deep, h)
    case False{}:
      anew.its(m, deep, h, d)

def again.its(b: Bool, +s: Lk.Step, +deep: Nat, +h: Nt.Home, +d: Ol.Def(h)) -> {Its(Lk.Step.linked(Lk.Step.again(b, s, deep)), h) == Its(Lk.Step.linked(s), h) : Maybe<&2, Ob.Obj>}:
  match b:
    case True{}:
      {==}
    case False{}:
      anew.its(Lk.Step.linked(s), deep, h, d)

# FACT: the objects after a step are those after its edits
def step.its(+l: Lk.Linked, +rt: Ob.Obj, +es: List<&2, Be.Edit<Ob.Obj>>, +h: Nt.Home, +d: Ol.Def(h)) -> {Its(Lk.Step.linked(Lk.Linked.step(l, rt, es)), h) == Its(Lk.Linked.edited(l, rt, es), h) : Maybe<&2, Ob.Obj>}:
  +dp = Lk.Pages.depth()
  +m = Lk.Linked.edited(l, rt, es)
  +s = Mk.Tried(l, rt, es, dp)
  %Equal.sym(Lk.Step, Lk.Linked.step(l, rt, es), Lk.Step.again(Lk.Step.keeps(s), s, dp), Mk.step.is(l, rt, es)) : {Its(Lk.Step.linked(_), h) == Its(m, h) : Maybe<&2, Ob.Obj>}
  Equal.trans(Maybe<&2, Ob.Obj>, Its(Lk.Step.linked(Lk.Step.again(Lk.Step.keeps(s), s, dp)), h), Its(Lk.Step.linked(s), h), Its(m, h), again.its(Lk.Step.keeps(s), s, dp, h, d), if.its(Mk.Starts(l, rt, es), l, m, es, dp, h, d))

def next.its(+t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +h: Nt.Home, +d: Ol.Def(h), +f: Tu.Fair(Ob.Obj, Tn.Turn.edits(Ob.Obj, Ob.Obj, t), Tn.Turns.homes(Ob.Obj, Ob.Obj, ts)), e: {Its(Tn.Turns.linked(ts), h) == G.Get(Ob.Obj, Tn.Turns.homes(Ob.Obj, Ob.Obj, ts), h) : Maybe<&2, Ob.Obj>}) ->
  {Its(Lk.Linked.edited(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t)), h) == G.Get(Ob.Obj, Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), h) : Maybe<&2, Ob.Obj>}:
  edited.its(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), Tn.Turns.homes(Ob.Obj, Ob.Obj, ts), h, d, turns.is(ts), f, e)

def turn.its(+t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +h: Nt.Home, +d: Ol.Def(h)) -> {Its(Tn.Turns.linked(Con{t, ts}), h) == Its(Lk.Linked.edited(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t)), h) : Maybe<&2, Ob.Obj>}:
  step.its(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), h, d)

def turns.its(ts: Tn.Turns(Ob.Obj, Ob.Obj), +h: Nt.Home, +d: Ol.Def(h), +r: Tn.Right(ts)) -> {Its(Tn.Turns.linked(ts), h) == G.Get(Ob.Obj, Tn.Turns.homes(Ob.Obj, Ob.Obj, ts), h) : Maybe<&2, Ob.Obj>}:
  match ts:
    case Nil{}:
      Mb.empty.obj(h)
    case Con{+t, +rest}:
      Equal.trans(Maybe<&2, Ob.Obj>, Its(Tn.Turns.linked(Con{t, rest}), h), Its(Lk.Linked.edited(Tn.Turns.linked(rest), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t)), h), G.Get(Ob.Obj, Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, rest}), h), turn.its(t, rest, h, d),
        next.its(t, rest, h, d, right.fair(t, rest, r), turns.its(rest, h, d, right.rest(t, rest, r))))

# FACT: the objects after the edits of a turn, before the look at the layout and the names
def comes.its(+t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +c: Li.Comes(t, ts), +h: Nt.Home, +d: Ol.Def(h)) -> {Its(Lk.Linked.edited(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t)), h) == G.Get(Ob.Obj, Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), h) : Maybe<&2, Ob.Obj>}:
  next.its(t, ts, h, d, comes.fair(t, ts, c), turns.its(ts, h, d, comes.right(t, ts, c)))

def comes.objects(+t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +comes: Li.Comes(t, ts), +h: Nt.Home, +side: Ol.Def(h)) -> {Its(Tn.Turns.linked(Con{t, ts}), h) == G.Get(Ob.Obj, Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), h) : Maybe<&2, Ob.Obj>}:
  Equal.trans(Maybe<&2, Ob.Obj>, Its(Tn.Turns.linked(Con{t, ts}), h), Its(Lk.Linked.edited(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t)), h), G.Get(Ob.Obj, Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), h), turn.its(t, ts, h, side), comes.its(t, ts, comes, h, side))

# LAW
def Li.the_turns_objects(t, ts, comes, h, side):
  comes.objects(t, ts, comes, h, side)

# A program that is made again
# ----------------------------

# what a turn rests on, and a depth
def Ctx() -> Data:
  Sigma<&2, &2, Tn.Turn(Ob.Obj, Ob.Obj), t => Sigma<&2, &2, Tn.Turns(Ob.Obj, Ob.Obj), ts => K.P2(Li.Comes(t, ts), Nat)>>

def Ctx.homes(x: Ctx()) -> G.Reg(Ob.Obj):
  (+t, y) = x
  (+ts, _) = y
  Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts})

# the program after the edits of the turn, before the look at the layout
def Edited(+t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj)) -> Lk.Linked:
  Lk.Linked.edited(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t))

# with its pages, before the look at the names
def Stepped(+t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +deep: Nat) -> Lk.Linked:
  Lk.Step.linked(Lk.Step.on(Tn.Turns.linked(ts), Edited(t, ts), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), deep))

def anew.get(+m: Lk.Linked, +h: Nt.Home, +d: Ol.Def(h)) -> {G.Get(Ob.Obj, G.Reg.edits(Ob.Obj, Mk.Again(m), Nil{}), h) == Its(m, h) : Maybe<&2, Ob.Obj>}:
  %Ag.again.is(m) : {G.Get(Ob.Obj, G.Reg.edits(Ob.Obj, _, Nil{}), h) == Its(m, h) : Maybe<&2, Ob.Obj>}
  Ag.again.get(Lk.Linked.members(m), h, d)

def anew.homed(+m: Lk.Linked) -> Ag.Homed(G.Reg.edits(Ob.Obj, Mk.Again(m), Nil{})):
  %Ag.again.is(m) : Ag.Homed(G.Reg.edits(Ob.Obj, _, Nil{}))
  Ag.edits.homed(Ag.Again(Lk.Linked.members(m)), Nil{}, Nil{}, Ag.again.fair(Lk.Linked.members(m)), Unit{})

# FACT: the edits that make a program again are edits of no program
def anew.fair(+m: Lk.Linked) -> Tu.Fair(Ob.Obj, Mk.Again(m), Nil{}):
  %Ag.again.is(m) : Tu.Fair(Ob.Obj, _, Nil{})
  Ag.again.fair(Lk.Linked.members(m))

def anew.is(+m: Lk.Linked) -> G.Is(Ob.Obj, G.Reg.edits(Ob.Obj, Mk.Again(m), Nil{})):
  G.edits.is(Ob.Obj, Mk.Again(m), Nil{}, Unit{})

def comes.homed(+t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +c: Li.Comes(t, ts)) -> Ag.Homed(Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts})):
  next.homed(t, ts, comes.fair(t, ts, c), turns.homed(ts, comes.right(t, ts, c)))

# m has the objects of the turn, so it is made again with its homes
def anew.same(+m: Lk.Linked, +t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +c: Li.Comes(t, ts), +h: Nt.Home, +d: Ol.Def(h), e: {Its(m, h) == Its(Edited(t, ts), h) : Maybe<&2, Ob.Obj>}) -> {G.Get(Ob.Obj, G.Reg.edits(Ob.Obj, Mk.Again(m), Nil{}), h) == G.Get(Ob.Obj, Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), h) : Maybe<&2, Ob.Obj>}:
  Equal.trans(Maybe<&2, Ob.Obj>, G.Get(Ob.Obj, G.Reg.edits(Ob.Obj, Mk.Again(m), Nil{}), h), Its(m, h), G.Get(Ob.Obj, Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), h), anew.get(m, h, d),
    Equal.trans(Maybe<&2, Ob.Obj>, Its(m, h), Its(Edited(t, ts), h), G.Get(Ob.Obj, Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), h), e, comes.its(t, ts, c, h, d)))

def Ctx.edited(x: Ctx()) -> G.Reg(Ob.Obj):
  (+t, y) = x
  (+ts, _) = y
  G.Reg.edits(Ob.Obj, Mk.Again(Edited(t, ts)), Nil{})

def edited.same(+x: Ctx(), +h: Nt.Home, +d: Ol.Def(h)) -> {G.Get(Ob.Obj, Ctx.edited(x), h) == G.Get(Ob.Obj, Ctx.homes(x), h) : Maybe<&2, Ob.Obj>}:
  (+t, y) = x
  (+ts, z) = y
  (+c, _) = z
  anew.same(Edited(t, ts), t, ts, c, h, d, {==})

def edited.back(+x: Ctx(), +h: Nt.Home, +d: Ol.Def(h)) -> {G.Get(Ob.Obj, Ctx.homes(x), h) == G.Get(Ob.Obj, Ctx.edited(x), h) : Maybe<&2, Ob.Obj>}:
  Equal.sym(Maybe<&2, Ob.Obj>, G.Get(Ob.Obj, Ctx.edited(x), h), G.Get(Ob.Obj, Ctx.homes(x), h), edited.same(x, h, d))

# FACT: when the layout is another one, the program is made again with its homes
def again.edited(+t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +c: Li.Comes(t, ts)) -> {G.Reg.edits(Ob.Obj, Mk.Again(Edited(t, ts)), Nil{}) == Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}) : G.Reg(Ob.Obj)}:
  Ag.homes.same(~Ctx(), ~Ctx.edited, ~Ctx.homes, ~edited.same, ~edited.back, (t, (ts, (c, 0n))), anew.is(Edited(t, ts)), turns.is(Con{t, ts}), anew.homed(Edited(t, ts)), comes.homed(t, ts, c))

def Ctx.stepped(x: Ctx()) -> G.Reg(Ob.Obj):
  (+t, y) = x
  (+ts, z) = y
  (_, +deep) = z
  G.Reg.edits(Ob.Obj, Mk.Again(Stepped(t, ts, deep)), Nil{})

def stepped.same(+x: Ctx(), +h: Nt.Home, +d: Ol.Def(h)) -> {G.Get(Ob.Obj, Ctx.stepped(x), h) == G.Get(Ob.Obj, Ctx.homes(x), h) : Maybe<&2, Ob.Obj>}:
  (+t, y) = x
  (+ts, z) = y
  (+c, +deep) = z
  anew.same(Stepped(t, ts, deep), t, ts, c, h, d, on.its(Tn.Turns.linked(ts), Edited(t, ts), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), deep, h))

def stepped.back(+x: Ctx(), +h: Nt.Home, +d: Ol.Def(h)) -> {G.Get(Ob.Obj, Ctx.homes(x), h) == G.Get(Ob.Obj, Ctx.stepped(x), h) : Maybe<&2, Ob.Obj>}:
  Equal.sym(Maybe<&2, Ob.Obj>, G.Get(Ob.Obj, Ctx.stepped(x), h), G.Get(Ob.Obj, Ctx.homes(x), h), stepped.same(x, h, d))

# FACT: when the names do not stay, too
def again.stepped(+t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +c: Li.Comes(t, ts), +deep: Nat) -> {G.Reg.edits(Ob.Obj, Mk.Again(Stepped(t, ts, deep)), Nil{}) == Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}) : G.Reg(Ob.Obj)}:
  Ag.homes.same(~Ctx(), ~Ctx.stepped, ~Ctx.homes, ~stepped.same, ~stepped.back, (t, (ts, (c, deep))), anew.is(Stepped(t, ts, deep)), turns.is(Con{t, ts}), anew.homed(Stepped(t, ts, deep)), comes.homed(t, ts, c))
