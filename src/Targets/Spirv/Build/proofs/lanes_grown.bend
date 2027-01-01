# What a lane did, when it shows its calls behind the jump
# ========================================================
#
# A jump ends a call, and in the same pass the lane may offer calls that it noted (Show of ../../Machine/group.bend). In the number of ./lanes_went.bend both are one step: an offer is new only when its task went on. So who owns the jump
# says what the lane did for each list of new offers (Grown), and `next` of ./lanes_grown_next.bend gives it from the steps of the task.
#
#   All.more    the state a, where the task of the lane l has the offers ds too, behind those that it has
#   Kept        the words v count as u does, and each offer that is lost in u is lost in v. The records of new offers may be any

import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_went.bend as W
import ./lanes_went_steps.bend as St

def Entries() -> Data:
  List<&2, S.Entry>

def Task.runs(t: S.Task, +l: Nat) -> Bool:
  match t:
    case S.Task{_, S.Hand.runs{m}, _, _}:
      Nat.is_eq(m, l)
    case _:
      False{}

def Task.more(t: S.Task, +ds: Entries()) -> S.Task:
  match t:
    case S.Task{own, h, p, es}:
      S.Task{own, h, p, List.append(&2, S.Entry, es, ds)}

def Tasks.more(ts: W.Tasks(), +l: Nat, +ds: Entries()) -> W.Tasks():
  match ts:
    case Nil{}:
      Nil{}
    case Con{+t, +rest}:
      Bool.pick(W.Tasks(), Task.runs(t, l), Con{Task.more(t, ds), rest}, Con{t, Tasks.more(rest, l, ds)})

def All.more(a: S.All, +l: Nat, +ds: Entries()) -> S.All:
  match a:
    case S.All{ts, ss, ck}:
      S.All{Tasks.more(ts, l, ds), ss, ck}

# the offers that the task may have, as W.Task.new says it
def Task.fits(+bl: S.Blocks(), t: S.Task) -> Data:
  match t:
    case S.Task{+own, _, +p, +es}:
      Gc.And(Gc.Le(List.length(&2, S.Entry, es), 8n), W.Entries.open(es, bl, p, W.Own.frames(own)))

# those of the lane l
def Tasks.fit(ts: W.Tasks(), +bl: S.Blocks(), +l: Nat) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{+t, +rest}:
      Bool.pick(Data, Task.runs(t, l), Task.fits(bl, t), Tasks.fit(rest, bl, l))

# a word of the first lane, as the number reads it
def Num(+two: Nat, +u: Mm.Buffers, +v: Mm.Buffers, +i: U32) -> Data:
  {W.At(two, u, i) == W.At(two, v, i) : Nat}

# all that the number reads, but the flags of the offers
def Counts(+two: Nat, +u: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Gc.And(Gc.And({W.Room(u, 1) == W.Room(v, 1) : Nat}, Gc.And({W.Room(u, 2) == W.Room(v, 2) : Nat}, {W.Pages(u) == W.Pages(v) : Nat})), Gc.And(Gc.And(Num(two, u, v, G.At.mode()), Gc.And(Num(two, u, v, G.At.class()), Num(two, u, v, G.At.less()))),
    Gc.And(Gc.And(Num(two, u, v, G.At.last()), Num(two, u, v, G.At.short())), Gc.And(Num(two, u, v, G.At.idle()), Num(two, u, v, G.At.ground())))))

def Kept(+two: Nat, +b: S.All, +u: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Gc.And(Counts(two, u, v), St.Grown(W.Lost(b, u), W.Lost(b, v)))

# from the ghost a, with r turns left and the words bs, to b with any more offers, q and words that count as u
def Grown(t: N.Turn, +l: Nat, +a: S.All, +r: Nat, +bs: Mm.Buffers, +b: S.All, +q: Nat, +u: Mm.Buffers) -> Type:
  match t:
    case N.Turn{+g, +x, +s, +r0, +e, +w}:
      @+ds: Entries() -> @+v: Mm.Buffers -> Tasks.fit(N.All.tasks(All.more(b, l, ds)), N.Prog.blocks(g), l) -> S.All.once(All.more(b, l, ds)) -> Kept(N.Prog.two(g), b, u, v) ->
        W.Went(N.Turn{g, x, s, r0, e, w}, l, a, r, bs, W.Seen(N.Prog.two(g), All.more(b, l, ds), v), q, v)
