# What a lane did in its turn
# ===========================
#
# UNFINISHED: for Lane.law of lanes_main.bend, which nothing here proves. That the state is there again after a dispatch does not say that a run of dispatches ends: the same state could come for ever. Went says what moved, so that the
# number of handover/progress.txt falls. It is a chain of steps (Step), and in the chain of the first lane one step or more is progress. FACT after: so Went from A to B and from B to C gives Went from A to C.
#
# r: the turns that the first lane still has in its call, at most (Left). At the start of a call this is the most that any call takes. A collection for the call starts it again (again of N.Far), once: then fewer are left than before it.
#
# The parts of the number, the one that counts most first. All but Own and Jobs are functions of the state (Before, Place, After):
#   Again   1, and 0 when there is no way back any more: no checkpoint, and the mode is off or the program is at its value
#   Live    1, and 0 when the program is at its value
#   Off     1, and 0 when the mode is off. This is so after the way back, and after a refusal, where the way back may come yet
#   Room, Pages, Class, Less    how much the memory and the arrays may still grow, and what the first lane knows of it; how much smaller a piece can be, and how many fewer pieces
#   Own     steps of Flow of the first task, which is the program
#   Mode, Short, Waits    a stop, what the first lane asked the host for, and whether it has parked the program
#   Jobs    the other tasks, and the offers that nobody has yet (Free). lanes_jobs.bend gives them a weight
#   Hand, Passes, Turns    what a parked first lane does; how often its call may still go over into another one with no step of Flow; the turns that its call still has
# Each lane but the first one leaves all of them but Jobs, and there it adds nothing.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/writes.bend as W
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../../../Compiler/Native/calls.bend as Nc
import ./lanes_state.bend as S
import ./lanes_now.bend as N

def Nats() -> Data:
  List<&2, Nat>

def Tasks() -> Data:
  List<&2, S.Task>

def No() -> Data:
  {False{} == True{} : Bool}

# Words
# -----

# the word i of the first lane, as a number
def At(+two: Nat, +bs: Mm.Buffers, +i: U32) -> Nat:
  U32.to_nat(Maybe.default(&2, U32, S.Link(bs, two, i), 0))

def At.is(+two: Nat, +bs: Mm.Buffers, +i: U32, +x: U32) -> Bool:
  Nat.is_eq(At(two, bs, i), U32.to_nat(x))

# the pages that the first lane knows of
def Pages(+bs: Mm.Buffers) -> Nat:
  U32.to_nat(Maybe.default(&2, U32, Me.Read(bs, 0, G.Pages.all()), 0))

# how many words the buffer b may still get
def Room(+bs: Mm.Buffers, +b: U32) -> Nat:
  Nat.sub(Nat.mul(N.Pages.most(), 16384n), U32.to_nat(Maybe.default(&2, U32, W.Size(bs, b), 0)))

# The program
# -----------

def Point.live(p: S.Point) -> Nat:
  match p:
    case S.Point.call{Ss.Call.done{_}}:
      0n
    case _:
      1n

def Point.parked(p: S.Point) -> Nat:
  match p:
    case S.Point.waits{_, _, _, _}:
      1n
    case _:
      0n

# the first task
def Root(a: S.All, f: S.Point -> Nat) -> Nat:
  match a:
    case S.All{Con{S.Task{_, _, p, _}, _}, _, _}:
      f(p)
    case _:
      0n

# whether the turn may still go back: it has a checkpoint, or it may still get one. After a refusal the mode is off, and the checkpoint is still there: then the way back is still open
def Again(a: S.All, +off: Bool) -> Nat:
  match a:
    case S.All{_, _, Some{_}}:
      1n
    case S.All{+ts, +ss, None{}}:
      Bool.pick(Nat, off, 0n, Root(S.All{ts, ss, None{}}, p => Point.live(p)))

# the parts before Own
def Before(+two: Nat, +a: S.All, +bs: Mm.Buffers) -> Nats():
  [Again(a, At.is(two, bs, G.At.mode(), G.Mode.off())), Root(a, p => Point.live(p)), Bool.pick(Nat, At.is(two, bs, G.At.mode(), G.Mode.off()), 0n, 1n), Room(bs, 1), Room(bs, 2), Nat.sub(N.Pages.most(), Pages(bs)), Nat.sub(3n, At(two, bs, G.At.class())), Nat.sub(6n, At(two, bs, G.At.less()))]

def Has(xs: List<&2, U32>, +m: Nat) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{x, rest}:
      Bool.or(Nat.is_eq(m, U32.to_nat(x)), Has(rest, m))

# The last stop of a turn may come after another one (At.last 2, then 1). Any other mode than these is the one before the first lane has seen its forks
def Mode(+last: Bool, +m: Nat) -> Nat:
  Bool.pick(Nat, Has([G.Mode.stop()], m), Bool.pick(Nat, last, 5n, 4n), Bool.pick(Nat, Has([G.Mode.none(), G.Mode.asked()], m), 2n, Bool.pick(Nat, Has([G.Mode.many(), G.Mode.off()], m), 1n, 3n)))

# those between Own and Jobs
def Place(+two: Nat, +a: S.All, +bs: Mm.Buffers) -> Nats():
  [Mode(At.is(two, bs, G.At.last(), 2), At(two, bs, G.At.mode())), Nat.sub(3n, At(two, bs, G.At.short())), Root(a, p => Point.parked(p))]

# The first lane at work for others
# ---------------------------------

def Is.first(h: S.Hand) -> Bool:
  match h:
    case S.Hand.runs{l}:
      Nat.is_eq(l, 0n)
    case S.Hand.leaves{l}:
      Nat.is_eq(l, 0n)
    case _:
      False{}

# whether the frame of the offer still waits for the hole, so the work has not begun
def Point.is_new(p: S.Point) -> Bool:
  match p:
    case S.Point.call{Ss.Call.block{_, Fl.Way.frame{}, Fl.Val.con{Fl.Val.opq{}, _}, _}}:
      True{}
    case _:
      False{}

# It ran for a while, it leaves, it has no work, it has just begun: between two of the third kind there is a step of a job. idle: in how many dispatches it had no work
def Hand.number(h: S.Hand, +is_new: Bool) -> Nat:
  match h:
    case S.Hand.leaves{_}:
      Nat.mul(3n, 66n)
    case _:
      Bool.pick(Nat, is_new, 66n, Nat.mul(4n, 66n))

def Hands(ts: Tasks(), +idle: Nat) -> Nat:
  match ts:
    case Nil{}:
      Nat.add(Nat.mul(2n, 66n), Nat.sub(65n, idle))
    case Con{S.Task{_, +h, +p, _}, +rest}:
      Bool.pick(Nat, Is.first(h), Hand.number(h, Point.is_new(p)), Hands(rest, idle))

def Hand.of(a: S.All, +idle: Nat) -> Nat:
  match a:
    case S.All{+ts, _, _}:
      Hands(S.Tasks.rest(ts), idle)

# How often a call may still go over into another one with no step of Flow (Goes.over of sim_then.bend), at most: the turns left begin again there, and nothing else says so. Rt.eval makes a constructor a pair, and evaluates that; then
# it goes to a block or to a frame. Rt.apply goes to Rt.call, and Rt.call to a function
def Eval.passes(v: Fl.Val) -> Nat:
  match v:
    case Fl.Val.ctor{_, _}:
      2n
    case _:
      1n

def Call.passes(c: Ss.Call) -> Nat:
  match c:
    case Ss.Call.eval{v, _}:
      Eval.passes(v)
    case Ss.Call.apply{_, _, _, _}:
      2n
    case Ss.Call.call{_, _, _, _, _}:
      1n
    case _:
      0n

# A task that waits goes on with its call beside, with no step of Flow: so it has as many as any call
def Point.passes(p: S.Point) -> Nat:
  match p:
    case S.Point.call{c}:
      Call.passes(c)
    case _:
      2n

# for the call of the first lane, in the program or in a job
def Passes(ts: Tasks()) -> Nat:
  match ts:
    case Nil{}:
      0n
    case Con{S.Task{_, h, p, _}, rest}:
      Bool.pick(Nat, Is.first(h), Point.passes(p), Passes(rest))

# those after Jobs
def After(+two: Nat, +a: S.All, +r: Nat, +bs: Mm.Buffers) -> Nats():
  [Hand.of(a, At(two, bs, G.At.idle())), Passes(N.All.tasks(a)), r]

# Jobs
# ----

def Names() -> Data:
  List<&2, S.Named>

def Note.at(+bs: Mm.Buffers, +id: Nat, +i: U32) -> Nat:
  U32.to_nat(Maybe.default(&2, U32, Me.Read(bs, 1, U32.add(Ls.At(id), i)), 0))

# the record id says that its work was lost: a worker had it and gave it back, and the flag of one of the banks is 3 (Phase and Record.flags of ../../Machine/group.bend). A new record has 0 there, and nobody writes 0 again: so no lane
# gets this offer a second time
def Is.lost(+bs: Mm.Buffers, +id: Nat) -> Bool:
  Bool.or(Nat.is_eq(Note.at(bs, id, 2), 3n), Nat.is_eq(Note.at(bs, id, 3), 3n))

def Lost.of(ids: Nats(), +bs: Mm.Buffers) -> Nats():
  match ids:
    case Nil{}:
      Nil{}
    case Con{+id, +rest}:
      Bool.pick(Nats(), Is.lost(bs, id), Con{id, Lost.of(rest, bs)}, Lost.of(rest, bs))

# the offers of a whose work was lost
def Lost(a: S.All, +bs: Mm.Buffers) -> Nats():
  match a:
    case S.All{ts, _, _}:
      Lost.of(S.Tasks.wants(ts), bs)

# the offers that somebody has, or that have a value, or that are lost (ls)
def Had(a: S.All, ls: Nats()) -> Nats():
  match a:
    case S.All{ts, ss, _}:
      List.append(&2, Nat, S.Tasks.owns(ts), List.append(&2, Nat, S.Said.ids(ss), ls))

# the offers of es that nobody has yet
def Entries.free(es: List<&2, S.Entry>, +had: Nats()) -> Names():
  match es:
    case Nil{}:
      Nil{}
    case Con{S.Entry{+id, +o, S.Phase.open{}, _}, +rest}:
      Bool.pick(Names(), S.Nats.has(had, id), Entries.free(rest, had), Con{S.Named{id, o}, Entries.free(rest, had)})
    case Con{_, rest}:
      Entries.free(rest, had)

def Task.free(t: S.Task, +had: Nats()) -> Names():
  match t:
    case S.Task{_, _, _, es}:
      Entries.free(es, had)

def Tasks.free(ts: Tasks(), +had: Nats()) -> Names():
  match ts:
    case Nil{}:
      Nil{}
    case Con{t, rest}:
      List.append(&2, S.Named, Task.free(t, had), Tasks.free(rest, had))

def Free(+a: S.All, +ls: Nats()) -> Names():
  Tasks.free(N.All.tasks(a), Had(a, ls))

def In(xs: Names(), +n: S.Named) -> Data:
  match xs:
    case Nil{}:
      No()
    case Con{x, rest}:
      Gc.Alt({x == n : S.Named}, In(rest, n))

def All.in(xs: Names(), +ys: Names()) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{+x, rest}:
      Gc.And(In(ys, x), All.in(rest, ys))

def Task.in(ts: Tasks(), +t: S.Task) -> Data:
  match ts:
    case Nil{}:
      No()
    case Con{x, rest}:
      Gc.Alt({x == t : S.Task}, Task.in(rest, t))

def Task.own(t: S.Task) -> Maybe<&2, S.Own>:
  match t:
    case S.Task{own, _, _, _}:
      own

def Task.point(t: S.Task) -> S.Point:
  match t:
    case S.Task{_, _, p, _}:
      p

# A helper that began is not at the enter of the frame of its offer (S.Call.is_own, lanes_own.bend)
def Point.begun(own: Maybe<&2, S.Own>, p: S.Point) -> Data:
  match p:
    case S.Point.call{+c}:
      {S.Call.is_own(own, c) == False{} : Bool}
    case _:
      Unit

# The point p became q by n steps of Flow. The work for an offer enters the frame of the offer with a hole, and goes from there to the start of the call beside: this is one step more. From then on it stays above the frames that get its
# value, but for the last step.
# With no step it is at the same point, or its call went over into another one (Goes.over of sim_then.bend)
def Point.went(own: Maybe<&2, S.Own>, +bl: S.Blocks(), +p: S.Point, +q: S.Point, +n: Nat) -> Data:
  match own:
    case None{}:
      {Fl.State.run(n, bl, S.Point.step(bl, p)) == S.Point.step(bl, q) : Fl.Step}
    case Some{S.Own{+id, +o, +fs}}:
      +b = S.Offer.beside(o)
      +gs = Nc.Beside.frames(b, fs)
      Gc.Alt(Gc.And({n == 0n : Nat}, Gc.Alt({p == q : S.Point}, Gc.And(Gc.And(Point.begun(Some{S.Own{id, o, fs}}, p), Point.begun(Some{S.Own{id, o, fs}}, q)), {S.Point.step(bl, p) == S.Point.step(bl, q) : Fl.Step}))), Gc.Alt(Gc.And(Gc.Le(1n, n), Gc.And({Fl.State.run(n, bl, S.Point.step(bl, p)) == S.Point.step(bl, q) : Fl.Step}, Ss.Above(Nat.sub(n, 1n), bl, S.Point.step(bl, p), gs))),
        Gc.And(Gc.And(S.Offer.comes(bl, o), {p == S.Point.call{S.Offer.enter(o, fs)} : S.Point}), Hp.Ex(Nat, m => Gc.And({n == 1n+m : Nat}, Gc.And({Fl.State.run(m, bl, S.Beside.go(b, fs)) == S.Point.step(bl, q) : Fl.Step}, Ss.Above(Nat.sub(m, 1n), bl, S.Beside.go(b, fs), gs)))))))

# the frames that get the value of the work
def Own.frames(own: Maybe<&2, S.Own>) -> S.Frames():
  match own:
    case None{}:
      Nil{}
    case Some{S.Own{_, o, fs}}:
      Nc.Beside.frames(S.Offer.beside(o), fs)

# the open offers of a task at p wait on its frames, above those that get the value of its work (gs). S.Entry.fine says so too
def Entries.open(es: List<&2, S.Entry>, +bl: S.Blocks(), +p: S.Point, +gs: S.Frames()) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{S.Entry{_, S.Offer{+f, +b}, S.Phase.open{}, +fs}, rest}:
      Gc.And(Gc.And(S.Offer.fine(bl, S.Offer{f, b}),
        Gc.And(Hp.Ex(S.Frames(), us => {S.Point.stay(p) == List.append(&2, Fl.Frame, us, Con{f, fs}) : S.Frames()}), Hp.Ex(S.Frames(), us => {fs == List.append(&2, Fl.Frame, us, gs) : S.Frames()}))), Entries.open(rest, bl, p, gs))
    case Con{_, rest}:
      Entries.open(rest, bl, p, gs)

# what holds of a task that did a step: all its offers may be new. A task has at most 8 (N.Offers.most)
def Task.new(+bl: S.Blocks(), u: S.Task) -> Data:
  match u:
    case S.Task{+own, _, +p, +es}:
      Gc.And(Point.begun(own, p), Gc.And(Gc.Le(List.length(&2, S.Entry, es), 8n), Entries.open(es, bl, p, Own.frames(own))))

# no step of Flow: the call has as many goes left at most, and no new offer, or it has fewer, and then the offers may be new. Rt.eval and Rt.apply go over into the call of a function with no step, and that call makes its offers in the same pass
def Task.over(+bl: S.Blocks(), +had: Nats(), +had1: Nats(), +t: S.Task, +u: S.Task) -> Data:
  Gc.Alt(Gc.And(Gc.Le(Point.passes(Task.point(u)), Point.passes(Task.point(t))), All.in(Task.free(u, had1), Task.free(t, had))), Gc.And(Gc.Le(1n+Point.passes(Task.point(u)), Point.passes(Task.point(t))), Task.new(bl, u)))

# The task t became u by n steps of Flow
def Task.went(+bl: S.Blocks(), +had: Nats(), +had1: Nats(), +t: S.Task, +u: S.Task, +n: Nat) -> Data:
  Gc.And({Task.own(t) == Task.own(u) : Maybe<&2, S.Own>}, Gc.And(Point.went(Task.own(t), bl, Task.point(t), Task.point(u), n), Gc.Alt(Gc.And(Gc.Le(1n, n), Task.new(bl, u)), Gc.And({n == 0n : Nat}, Task.over(bl, had, had1, t, u)))))

# the work for an offer of xs, from its start on
def Task.fresh(+xs: Names(), +t: S.Task) -> Data:
  Hp.Ex(Nat, id => Hp.Ex(S.Offer, o => Hp.Ex(S.Frames(), fs => Hp.Ex(Nat, l => Gc.And(In(xs, S.Named{id, o}), {t == S.Task.new(id, o, fs, l) : S.Task})))))

# Each task now was there, or is the work for an offer that was free. A task that is lost has nobody here
def Jobs.went(us: Tasks(), +bl: S.Blocks(), +ts: Tasks(), +xs: Names(), +had: Nats(), +had1: Nats()) -> Data:
  match us:
    case Nil{}:
      Unit
    case Con{+u, rest}:
      Gc.And(Hp.Ex(S.Task, t => Hp.Ex(Nat, n => Gc.And(Gc.Alt(Task.in(ts, t), Task.fresh(xs, t)), Task.went(bl, had, had1, t, u, n)))), Jobs.went(rest, bl, ts, xs, had, had1))

def Named.ids(xs: Names()) -> Nats():
  match xs:
    case Nil{}:
      Nil{}
    case Con{S.Named{id, _}, rest}:
      Con{id, Named.ids(rest)}

# the offers with work, and those that are free
def Jobs.ids(+a: S.All, +ls: Nats()) -> Nats():
  List.append(&2, Nat, S.Tasks.owns(N.All.tasks(a)), Named.ids(Free(a, ls)))

# one job is over or lost, or it did a step
def Jobs.fell(+bl: S.Blocks(), +a: S.All, +ls: Nats(), +b: S.All, +ks: Nats()) -> Data:
  Gc.Alt(Hp.Ex(Nat, id => Gc.And(S.Yes(S.Nats.has(Jobs.ids(a, ls), id)), {S.Nats.has(Jobs.ids(b, ks), id) == False{} : Bool})),
    Hp.Ex(S.Task, t => Hp.Ex(S.Task, u => Hp.Ex(Nat, n => Gc.And(Gc.Le(1n, n), Gc.And(Gc.And(Gc.Alt(Task.in(S.Tasks.rest(N.All.tasks(a)), t), Task.fresh(Free(a, ls), t)), Task.in(S.Tasks.rest(N.All.tasks(b)), u)), Task.went(bl, Had(a, ls), Had(b, ks), t, u, n)))))))

# The number
# ----------

# a part of ys is less than that of xs, and those before it are the same, or all are the same and then more holds
def Lex(xs: Nats(), ys: Nats(), more: Data) -> Data:
  match xs ys:
    case Nil{} Nil{}:
      more
    case Con{+x, r} Con{+y, q}:
      Gc.Alt(Gc.Le(1n+y, x), Gc.And({x == y : Nat}, Lex(r, q, more)))
    case _ _:
      No()

# n steps of the program, or a call that goes over into one with fewer passes
def Ran(+n: Nat, +a: S.All, +b: S.All) -> Data:
  Gc.Alt(Gc.Le(1n, n), Gc.Le(1n+Root(b, p => Point.passes(p)), Root(a, p => Point.passes(p))))

# the first lane
def First.went(+bl: S.Blocks(), +two: Nat, +n: Nat, +a: S.All, +r: Nat, +bs: Mm.Buffers, +b: S.All, +q: Nat, +u: Mm.Buffers) -> Data:
  Lex(Before(two, a, bs), Before(two, b, u), Gc.Alt(Ran(n, a, b), Lex(Place(two, a, bs), Place(two, b, u), Gc.Alt(Jobs.fell(bl, a, Lost(a, bs), b, Lost(b, u)), Lex(After(two, a, r, bs), After(two, b, q, u), No())))))

# any other lane
def Other.went(+two: Nat, +n: Nat, +a: S.All, +r: Nat, +bs: Mm.Buffers, +b: S.All, +q: Nat, +u: Mm.Buffers) -> Data:
  Gc.And({n == 0n : Nat}, Gc.And({Before(two, a, bs) == Before(two, b, u) : Nats()}, Gc.And({Place(two, a, bs) == Place(two, b, u) : Nats()}, {After(two, a, r, bs) == After(two, b, q, u) : Nats()})))

def Step.is_done(s: Fl.Step) -> Bool:
  match s:
    case Fl.Step.done{_}:
      True{}
    case _:
      False{}

# The program itself went on by n steps. A run that is at its value stays there for any number of steps, so there n is 0
def Root.went(ts: Tasks(), us: Tasks(), +bl: S.Blocks(), +had: Nats(), +had1: Nats(), +n: Nat) -> Data:
  match ts us:
    case Con{+t, _} Con{+u, _}:
      Gc.And(Gc.Alt({n == 0n : Nat}, {Step.is_done(S.Point.step(bl, Task.point(t))) == False{} : Bool}), Task.went(bl, had, had1, t, u, n))
    case _ _:
      No()

# The way back: the program is at the call of the checkpoint, which it made before in this turn, and nothing else is there. The program may be at its value before: the last stop of a turn can be refused too
def Back.went(+bl: S.Blocks(), +s: Fl.Step, +two: Nat, +a: S.All, +bs: Mm.Buffers, +b: S.All, +u: Mm.Buffers) -> Data:
  Hp.Ex(Ss.Call, c => Gc.And({N.All.check(a) == Some{c} : Maybe<&2, Ss.Call>}, Hp.Ex(Nat, k => Gc.And({b == S.All{[S.Task{None{}, S.Hand.runs{0n}, S.Point.call{c}, Nil{}}], Nil{}, None{}} : S.All}, Gc.And({Fl.State.run(k, bl, s) == Ss.Call.step(bl, c) : Fl.Step},
    S.Yes(At.is(two, u, G.At.mode(), G.Mode.off())))))))

# A STEP, from the ghost a, with r turns of the first lane left in its call, and the buffers bs, to b, q and u. moves: it is progress. Else all that counts is as it was, but that jobs may be fewer
def Step(moves: Bool, t: N.Turn, +a: S.All, +r: Nat, +bs: Mm.Buffers, +b: S.All, +q: Nat, +u: Mm.Buffers) -> Data:
  match moves t:
    case True{} N.Turn{+g, _, +s, _, _, _}:
      Gc.Alt(Back.went(N.Prog.blocks(g), s, N.Prog.two(g), a, bs, b, u),
        Hp.Ex(Nat, n => Gc.And(Root.went(N.All.tasks(a), N.All.tasks(b), N.Prog.blocks(g), Had(a, Lost(a, bs)), Had(b, Lost(b, u)), n), Gc.And(Gc.And(S.All.once(b), Jobs.went(S.Tasks.rest(N.All.tasks(b)), N.Prog.blocks(g), S.Tasks.rest(N.All.tasks(a)), Free(a, Lost(a, bs)), Had(a, Lost(a, bs)), Had(b, Lost(b, u)))),
          First.went(N.Prog.blocks(g), N.Prog.two(g), n, a, r, bs, b, q, u)))))
    case False{} N.Turn{+g, _, _, _, _, _}:
      Gc.And(Root.went(N.All.tasks(a), N.All.tasks(b), N.Prog.blocks(g), Had(a, Lost(a, bs)), Had(b, Lost(b, u)), 0n), Gc.And(Gc.And(S.All.once(b), Jobs.went(S.Tasks.rest(N.All.tasks(b)), N.Prog.blocks(g), S.Tasks.rest(N.All.tasks(a)), Free(a, Lost(a, bs)), Had(a, Lost(a, bs)), Had(b, Lost(b, u)))),
        Other.went(N.Prog.two(g), 0n, a, r, bs, b, q, u)))

# WHAT COUNTS OF A STATE IN THE MIDDLE OF A DISPATCH. The first lane may have gone back to the checkpoint, and then its word At.ground is 0. The lanes after it do not know it yet, and the state still has the checkpoint and what they do (N.Mid.off).
# But the program is alone at the call of the checkpoint. With a checkpoint the word is not 0 before (Check.at), and without one S.All.back changes nothing: so in all other states this is a
def Seen(+two: Nat, +a: S.All, +bs: Mm.Buffers) -> S.All:
  Bool.pick(S.All, At.is(two, bs, G.At.ground(), 0), S.All.back(a), a)

# Chains
# ------

# one step for each of ks
def Chain(ks: List<&2, Bool>, +t: N.Turn, +a: S.All, +r: Nat, +bs: Mm.Buffers, +b: S.All, +q: Nat, +u: Mm.Buffers) -> Data:
  match ks:
    case Nil{}:
      Gc.And({a == b : S.All}, Gc.And({r == q : Nat}, {bs == u : Mm.Buffers}))
    case Con{+k, rest}:
      Hp.Ex(S.All, c => Hp.Ex(Nat, i => Hp.Ex(Mm.Buffers, v => Gc.And(Step(k, t, a, r, bs, c, i, v), Chain(rest, t, c, i, v, b, q, u)))))

def Any(ks: List<&2, Bool>) -> Bool:
  match ks:
    case Nil{}:
      False{}
    case Con{k, rest}:
      Bool.or(k, Any(rest))

# moved: there was progress
def Moved(+moved: Bool, +t: N.Turn, +a: S.All, +r: Nat, +bs: Mm.Buffers, +b: S.All, +q: Nat, +u: Mm.Buffers) -> Data:
  Hp.Ex(List<&2, Bool>, ks => Gc.And({Any(ks) == moved : Bool}, Chain(ks, t, a, r, bs, b, q, u)))

# WHAT THE LANE l DID: from the ghost a, with r turns of the first lane left in its call, and the buffers bs, to b, q and u. The first lane made progress
def Went(+t: N.Turn, +l: Nat, +a: S.All, +r: Nat, +bs: Mm.Buffers, +b: S.All, +q: Nat, +u: Mm.Buffers) -> Data:
  Moved(Nat.is_eq(l, 0n), t, a, r, bs, b, q, u)

def chain.then(ks: List<&2, Bool>, +js: List<&2, Bool>, +t: N.Turn, +a: S.All, +r: Nat, +bs: Mm.Buffers, +b: S.All, +q: Nat, +u: Mm.Buffers, +c: S.All, +i: Nat, +v: Mm.Buffers, h: Chain(ks, t, a, r, bs, b, q, u), k: Chain(js, t, b, q, u, c, i, v)) ->
  Chain(List.append(&2, Bool, ks, js), t, a, r, bs, c, i, v):
  match ks:
    case Nil{}:
      (ea, (er, eb)) = h
      %Equal.sym(S.All, a, b, ea) : Chain(js, t, _, r, bs, c, i, v)
      %Equal.sym(Nat, r, q, er) : Chain(js, t, b, _, bs, c, i, v)
      %Equal.sym(Mm.Buffers, bs, u, eb) : Chain(js, t, b, q, _, c, i, v)
      k
    case Con{+x, +rest}:
      (+d, (+m, (+w, (s, g)))) = h
      (d, (m, (w, (s, chain.then(rest, js, t, d, m, w, b, q, u, c, i, v, g, k)))))

def any.on(ks: List<&2, Bool>, +js: List<&2, Bool>) -> {Any(List.append(&2, Bool, ks, js)) == Bool.or(Any(ks), Any(js)) : Bool}:
  match ks:
    case Nil{}:
      {==}
    case Con{True{}, _}:
      {==}
    case Con{False{}, +rest}:
      any.on(rest, js)

# FACT: one after the other
def after(-x: Bool, -y: Bool, +t: N.Turn, +a: S.All, +r: Nat, +bs: Mm.Buffers, +b: S.All, +q: Nat, +u: Mm.Buffers, +c: S.All, +i: Nat, +v: Mm.Buffers, h: Moved(x, t, a, r, bs, b, q, u), k: Moved(y, t, b, q, u, c, i, v)) -> Moved(Bool.or(x, y), t, a, r, bs, c, i, v):
  (+ks, (ex, g)) = h
  (+js, (ey, f)) = k
  (List.append(&2, Bool, ks, js), ((%ex : {Any(List.append(&2, Bool, ks, js)) == Bool.or(_, y) : Bool}; (%ey : {Any(List.append(&2, Bool, ks, js)) == Bool.or(Any(ks), _) : Bool}; any.on(ks, js))), chain.then(ks, js, t, a, r, bs, b, q, u, c, i, v, g, f)))

# FACT: the first lane made progress, and then something, or first something without progress (l) and then progress
def first.then(l: Nat, +t: N.Turn, +a: S.All, +r: Nat, +bs: Mm.Buffers, +b: S.All, +q: Nat, +u: Mm.Buffers, +c: S.All, +i: Nat, +v: Mm.Buffers, h: Went(t, 0n, a, r, bs, b, q, u), k: Went(t, l, b, q, u, c, i, v)) -> Went(t, 0n, a, r, bs, c, i, v):
  match l:
    case 0n:
      after(True{}, True{}, t, a, r, bs, b, q, u, c, i, v, h, k)
    case 1n+_:
      after(True{}, False{}, t, a, r, bs, b, q, u, c, i, v, h, k)

def then.first(+l: Nat, +t: N.Turn, +a: S.All, +r: Nat, +bs: Mm.Buffers, +b: S.All, +q: Nat, +u: Mm.Buffers, +c: S.All, +i: Nat, +v: Mm.Buffers, h: Went(t, 1n+l, a, r, bs, b, q, u), k: Went(t, 0n, b, q, u, c, i, v)) -> Went(t, 0n, a, r, bs, c, i, v):
  after(False{}, True{}, t, a, r, bs, b, q, u, c, i, v, h, k)

# and two times without progress
def other.then(+l: Nat, +t: N.Turn, +a: S.All, +r: Nat, +bs: Mm.Buffers, +b: S.All, +q: Nat, +u: Mm.Buffers, +c: S.All, +i: Nat, +v: Mm.Buffers, h: Went(t, 1n+l, a, r, bs, b, q, u), k: Went(t, 1n+l, b, q, u, c, i, v)) -> Went(t, 1n+l, a, r, bs, c, i, v):
  after(False{}, False{}, t, a, r, bs, b, q, u, c, i, v, h, k)

# FACT: nothing at all, and one step
def none(+l: Nat, +t: N.Turn, +a: S.All, +r: Nat, +bs: Mm.Buffers) -> Went(t, 1n+l, a, r, bs, a, r, bs):
  (Nil{}, ({==}, ({==}, ({==}, {==}))))

def one(k: Bool, +t: N.Turn, +a: S.All, +r: Nat, +bs: Mm.Buffers, +b: S.All, +q: Nat, +u: Mm.Buffers, h: Step(k, t, a, r, bs, b, q, u)) -> Moved(k, t, a, r, bs, b, q, u):
  match k:
    case True{}:
      ([True{}], ({==}, (b, (q, (u, (h, ({==}, ({==}, {==}))))))))
    case False{}:
      ([False{}], ({==}, (b, (q, (u, (h, ({==}, ({==}, {==}))))))))

# How far the first lane is
# -------------------------

# THE TURNS THAT THE FIRST LANE HAS LEFT IN ITS CALL, at most, when no call takes more than most. f: the number that the state has of it (N.Lane.goes.far): each turn in the call is one more since its start. On the way back to a call it
# comes to the start in so many turns. When it collects for its call, before the lanes come, nothing else says so (Before, Place and Jobs stay): so that counts less than all of the call. After that collection the mode is another one.
# A collection in the middle of the turn starts the call again, and it does not ask for one a second time (N.Roomed): so each turn before it counts more than all of the call after it
def Left(+most: Nat, f: N.Far) -> Nat:
  match f:
    case N.Far.gathers{n, _}:
      Nat.sub(most, n)
    case N.Far.on{True{}, n, _}:
      1n+Nat.add(most, Nat.sub(most, n))
    case N.Far.on{False{}, n, _}:
      2n+Nat.add(most, Nat.add(most, Nat.sub(most, n)))
    case N.Far.to{n}:
      2n+Nat.add(most, Nat.add(most, Nat.add(most, n)))

# this is enough for all
def Top(+most: Nat) -> Nat:
  2n+Nat.add(most, Nat.add(most, Nat.add(most, most)))

def Near(+most: Nat, +f: N.Far) -> Data:
  Gc.Le(Left(most, f), Top(most))

def sub.falls(m: Nat, n: Nat, h: Gc.Le(1n+n, m)) -> Gc.Le(1n+Nat.sub(m, 1n+n), Nat.sub(m, n)):
  match m n h:
    case 0n _ h:
      K.ff(Gc.Le(1n+Nat.sub(0n, 1n+n), Nat.sub(0n, n)), h)
    case 1n+(+p) 0n _:
      %Equal.sym(Nat, Nat.sub(p, 0n), p, K.sub.zero(p)) : Gc.Le(1n+_, 1n+p)
      K.le.refl(p)
    case 1n+p 1n+q h:
      sub.falls(p, q, h)

def add.falls(m: Nat, +x: Nat, +y: Nat, h: Gc.Le(1n+x, y)) -> Gc.Le(1n+Nat.add(m, x), Nat.add(m, y)):
  match m:
    case 0n:
      h
    case 1n+(+p):
      add.falls(p, x, y, h)

def add.le(m: Nat, +x: Nat) -> Gc.Le(m, Nat.add(m, x)):
  match m:
    case 0n:
      K.le.of_zero(x)
    case 1n+(+p):
      add.le(p, x)

# FACTS: each turn leaves one less. A turn that stays in its call
def on.falls(again: Bool, +most: Nat, +n: Nat, +a: Bool, +b: Bool, h: Gc.Le(1n+n, most)) -> Gc.Le(1n+Left(most, N.Far.on{again, 1n+n, a}), Left(most, N.Far.on{again, n, b})):
  match again:
    case True{}:
      add.falls(most, Nat.sub(most, 1n+n), Nat.sub(most, n), sub.falls(most, n, h))
    case False{}:
      add.falls(most, Nat.add(most, Nat.sub(most, 1n+n)), Nat.add(most, Nat.sub(most, n)), add.falls(most, Nat.sub(most, 1n+n), Nat.sub(most, n), sub.falls(most, n, h)))

# one behind which the call starts again
def again.falls(+most: Nat, +n: Nat, +a: Bool, +b: Bool) -> Gc.Le(1n+Left(most, N.Far.on{True{}, 0n, a}), Left(most, N.Far.on{False{}, n, b})):
  %Equal.sym(Nat, Nat.sub(most, 0n), most, K.sub.zero(most)) : Gc.Le(2n+Nat.add(most, _), 2n+Nat.add(most, Nat.add(most, Nat.sub(most, n))))
  K.le.mono(most, most, Nat.add(most, Nat.sub(most, n)), add.le(most, Nat.sub(most, n)))

# one of a collection for the call
def gathers.falls(+most: Nat, +n: Nat, +a: Bool, +b: Bool, h: Gc.Le(1n+n, most)) -> Gc.Le(1n+Left(most, N.Far.gathers{1n+n, a}), Left(most, N.Far.gathers{n, b})):
  sub.falls(most, n, h)

# one that begins it
def begins.falls(again: Bool, +most: Nat, +n: Nat, +k: Nat, +a: Bool, +b: Bool) -> Gc.Le(1n+Left(most, N.Far.gathers{k, a}), Left(most, N.Far.on{again, n, b})):
  match again:
    case True{}:
      K.le.trans(Nat.sub(most, k), most, Nat.add(most, Nat.sub(most, n)), K.sub.le(most, k), add.le(most, Nat.sub(most, n)))
    case False{}:
      K.le.trans(Nat.sub(most, k), most, 1n+Nat.add(most, Nat.add(most, Nat.sub(most, n))), K.sub.le(most, k),
        K.le.trans(most, Nat.add(most, Nat.add(most, Nat.sub(most, n))), 1n+Nat.add(most, Nat.add(most, Nat.sub(most, n))), add.le(most, Nat.add(most, Nat.sub(most, n))), K.le.right(1n, Nat.add(most, Nat.add(most, Nat.sub(most, n))))))

# one on the way back to it
def to.falls(+most: Nat, +n: Nat) -> Gc.Le(1n+Left(most, N.Far.to{n}), Left(most, N.Far.to{1n+n})):
  add.falls(most, Nat.add(most, Nat.add(most, n)), Nat.add(most, Nat.add(most, 1n+n)), add.falls(most, Nat.add(most, n), Nat.add(most, 1n+n), add.falls(most, n, 1n+n, K.le.refl(n))))

# and the last one of these, which ends at the start of the call
def there.falls(+most: Nat, +a: Bool) -> Gc.Le(1n+Left(most, N.Far.on{False{}, 0n, a}), Left(most, N.Far.to{1n})):
  %Equal.sym(Nat, Nat.sub(most, 0n), most, K.sub.zero(most)) : Gc.Le(3n+Nat.add(most, Nat.add(most, _)), 2n+Nat.add(most, Nat.add(most, Nat.add(most, 1n))))
  add.falls(most, Nat.add(most, most), Nat.add(most, Nat.add(most, 1n)), add.falls(most, most, Nat.add(most, 1n), (%K.add.comm(1n, most) : Gc.Le(1n+most, _); K.le.refl(1n+most))))

def near.on(again: Bool, +most: Nat, +n: Nat, +a: Bool) -> Near(most, N.Far.on{again, n, a}):
  match again:
    case True{}:
      K.le.trans(Nat.add(most, Nat.sub(most, n)), Nat.add(most, Nat.add(most, Nat.add(most, most))), 1n+Nat.add(most, Nat.add(most, Nat.add(most, most))),
        K.le.mono(most, Nat.sub(most, n), Nat.add(most, Nat.add(most, most)), K.le.trans(Nat.sub(most, n), most, Nat.add(most, Nat.add(most, most)), K.sub.le(most, n), add.le(most, Nat.add(most, most)))),
        K.le.right(1n, Nat.add(most, Nat.add(most, Nat.add(most, most)))))
    case False{}:
      +t = {K.le.trans(Nat.sub(most, n), most, Nat.add(most, most), K.sub.le(most, n), add.le(most, most)) : Gc.Le(Nat.sub(most, n), Nat.add(most, most))}
      K.le.mono(most, Nat.add(most, Nat.sub(most, n)), Nat.add(most, Nat.add(most, most)), K.le.mono(most, Nat.sub(most, n), Nat.add(most, most), t))

def near.gathers(+most: Nat, +n: Nat, +a: Bool) -> Near(most, N.Far.gathers{n, a}):
  +m3 = {Nat.add(most, Nat.add(most, Nat.add(most, most))) : Nat}
  K.le.trans(Nat.sub(most, n), most, 2n+m3, K.sub.le(most, n), K.le.trans(most, m3, 2n+m3, add.le(most, Nat.add(most, Nat.add(most, most))), K.le.right(2n, m3)))

def near.to(+most: Nat, +n: Nat, h: Gc.Le(n, most)) -> Near(most, N.Far.to{n}):
  K.le.mono(most, Nat.add(most, Nat.add(most, n)), Nat.add(most, Nat.add(most, most)), K.le.mono(most, Nat.add(most, n), Nat.add(most, most), K.le.mono(most, n, most, h)))

# THE WAY TO A JUMP. A stop behind the turn makes the place worse, so the last step of the turn is more than the place
# --------------------------------------------------------------------------------------------------------------------

def Above(+two: Nat, +n: Nat, +a: S.All, +bs: Mm.Buffers, +b: S.All, +u: Mm.Buffers) -> Data:
  Lex(Before(two, a, bs), Before(two, b, u), Ran(n, a, b))

# the last step of the turn is one of these
def Goes(t: N.Turn, +a: S.All, +r: Nat, +bs: Mm.Buffers, +b: S.All, +u: Mm.Buffers) -> Data:
  match t:
    case N.Turn{+g, +x, +s, +r0, +e, +w}:
      Hp.Ex(List<&2, Bool>, ks => Hp.Ex(S.All, c => Hp.Ex(Nat, i => Hp.Ex(Mm.Buffers, v => Gc.And(Chain(ks, N.Turn{g, x, s, r0, e, w}, a, r, bs, c, i, v), Hp.Ex(Nat, n =>
        Gc.And(Root.went(N.All.tasks(c), N.All.tasks(b), N.Prog.blocks(g), Had(c, Lost(c, v)), Had(b, Lost(b, u)), n),
          Gc.And(Gc.And(S.All.once(b), Jobs.went(S.Tasks.rest(N.All.tasks(b)), N.Prog.blocks(g), S.Tasks.rest(N.All.tasks(c)), Free(c, Lost(c, v)), Had(c, Lost(c, v)), Had(b, Lost(b, u)))), Above(N.Prog.two(g), n, c, v, b, u)))))))))

# the program is at hand: a first lane that works for an offer has parked it, and stops nobody
def When.runs(b: S.All, x: Data) -> Data:
  match b:
    case S.All{Con{S.Task{_, S.Hand.runs{_}, _, _}, _}, _, _}:
      x
    case _:
      Unit
