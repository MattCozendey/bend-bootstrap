# The frame that a lane watches, by the walk of its task
# ======================================================
#
# The variable Watch of a lane that works is the low half of the last frame that its task watches, as it was at some time of the walk of the task; 4294967295, when it watches none. Who changes the entries of a lane lets Top write it
# (../../Machine/group.bend). A collection at work moves the words of the frames, but not the variable, and behind it a new walk begins (N.Back of ./lanes_now.bend): so this speaks of a state of the walk (Seen). While the first
# lane collects for a call that it makes again (Lane.gathers) nothing is asked: Top runs at the end of it.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Link/proofs/state.bend as Ls
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ./lanes_state.bend as S
import ./lanes_sees.bend as Se
import ./lanes_all.bend as Al
import ./lanes_now.bend as N

# lo was the word p of the list of the frames that the lane watches, at some time of the walk since the call: after j1 of its j turns. A lane reads this word when a dispatch begins (Top). A collection at work moves the words, and a dispatch may
# begin there; so it is not always the word at the call
def Seen(+l: Nat, +g: N.Prog, +x: S.Cpu, +u: Mm.Buffers, +j: Nat, +s: S.Space, +p: Nat, +lo: U32) -> Data:
  Hp.Ex(Nat, j1 => Hp.Ex(S.Cpu, d => Hp.Ex(Mm.Buffers, v => Hp.Ex(Bool, last => Hp.Ex(N.Halfs(), hs => Gc.And(Gc.Le(j1, j), Gc.And(N.Since(j1, l, g, x, u, d, v, last, hs), {Me.Read(v, 1, Ls.At(S.Space.watch(s, p))) == Some{lo} : Maybe<&2, U32>})))))))

# lo is the low half of the last one of n frames and of the forks ys that the lane noted since the call
def Low(ys: N.Halfs(), n: Nat, +l: Nat, +g: N.Prog, +x: S.Cpu, +u: Mm.Buffers, +j: Nat, +s: S.Space, +lo: U32) -> Data:
  match ys n:
    case Con{N.Half{+a, _}, Nil{}} _:
      {lo == a : U32}
    case Con{_, rest} +n:
      Low(rest, n, l, g, x, u, j, s, lo)
    case Nil{} 0n:
      {lo == 4294967295 : U32}
    case Nil{} 1n+p:
      Seen(l, g, x, u, j, s, p, lo)

# N.Lane.goes.far of ./lanes_now.bend, with the frame: lo is the variable Watch
def Lane.goes(+i: Maybe<&2, N.Far>, g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +cs: S.Cells, +s: S.Space, +v: Mm.Buffers, +lo: U32) -> Data:
  match g:
    case N.Prog{+bs, +n, +y, +top, +two, +ms}:
      Hp.Ex(S.Cpu, x => Hp.Ex(S.Cpu, z => Hp.Ex(Mm.Buffers, u => Hp.Ex(Mm.Buffers, w => Hp.Ex(List<&2, Nt.Wd>, m => Hp.Ex(List<&2, Gc.Spot>, ks => Hp.Ex(Nat, j => Hp.Ex(N.Halfs(), hs => Hp.Ex(Nt.Wd, k => Hp.Ex(Bool, last => N.Asked(i, l, N.Far.on{j, last},
        Gc.And(Gc.And(Gc.And(N.Calls.in(u, two), N.Helper.far(l, y, u, ks, s)), N.Call.at(n, ms, top, l, c, k, x, u, Se.Cells.seen(cs, m, ks), s)), Gc.And(N.Since(j, l, N.Prog{bs, n, y, top, two, ms}, x, u, z, w, last, hs), Gc.And(Gc.And(S.Cpu.stands(z, v), Gc.And(Gc.And(N.Status.now(l, two, w, v), N.Unread(last, w, v)), N.Arrays.none(l, w))),
          Hp.Ex(List<&2, S.Noted>, xs => Hp.Ex(N.Halfs(), ys => Hp.Ex(Mm.Buffers, t => Gc.And(N.Noted.fine(xs, c, N.Entries.deep(es, S.Own.depth(own))), Gc.And(N.Halves.start(ys, hs), Gc.And(N.Notes.kept(ys, N.Task.count(own, es, xs), s, w, t),
            Gc.And(Gc.And(Se.Lane.held(l, y, ks, cs, s, m, t, v, two), N.Scan.same(t, v, two)), Gc.And(N.Task.words(own, c, k, es, xs, ys, v, two, Se.Cells.seen(cs, m, ks), s), Low(ys, N.Task.count(own, es, xs), l, N.Prog{bs, n, y, top, two, ms}, x, u, j, s, lo)))))))))))))))))))))))

# N.Task.goes.far, with the frame
def Task.goes(+i: Maybe<&2, N.Far>, +g: N.Prog, +e: U32, +said: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, +lo: U32, u: S.Task) -> Data:
  match u:
    case S.Task{+own, S.Hand.runs{+l}, S.Point.call{+c}, +es}:
      Gc.And(S.Records.at(es, cs), Hp.Ex(Mm.Buffers, v => Gc.And(S.View.of(bs, l, N.Prog.two(g), v), Gc.And(S.Link.is(v, N.Prog.two(g), G.At.epoch(), e), Gc.And(Gc.And(S.Link.is(v, N.Prog.two(g), 17, S.Doing(l, own)), Gc.And(N.Own.place(own, v, N.Prog.two(g)), N.Ready.of(v, N.Prog.two(g), own, es, said))),
        Hp.Ex(S.Space, s => Gc.And({S.Spaces.of(N.Cells.lanes(cs), l) == Some{s} : Maybe<&2, S.Space>}, Gc.Alt(Lane.goes(i, g, l, own, c, es, cs, s, v, lo), Gc.Alt(Gc.And(N.Lane.comes.far(i, g, l, own, c, es, cs, s, v), {lo == 4294967295 : U32}), N.Lane.gathers.far(i, g, l, own, c, es, cs, s, v))))))))))
    case _:
      Empty

# The lane l in the turn t, with the variables vs: its task, one of those of a, with the number i of the first lane. u: the buffers when the lane saves its words. In the dispatch in which the first lane stops the others, it has no such task
# (Open.off of ./lanes_lane.bend), and the epoch is the next one
def Task.looks(t: N.Turn, +l: Nat, +i: N.Far, +a: S.All, +cs: S.Cells, +vs: List<&2, U32>, +u: Mm.Buffers) -> Data:
  match t:
    case N.Turn{+g, _, _, _, +e, _}:
      Gc.Alt(Gc.And({l == 0n : Nat}, S.Link.is(u, N.Prog.two(g), G.At.epoch(), U32.inc(e))), Hp.Ex(U32, lo => Gc.And(S.Vars.has(vs, G.Watch(), lo), Hp.Ex(List<&2, S.Task>, xs => Hp.Ex(List<&2, S.Task>, ys => Hp.Ex(Maybe<&2, S.Own>, own => Hp.Ex(Ss.Call, c => Hp.Ex(List<&2, S.Entry>, es =>
        Gc.And({N.All.tasks(a) == Al.Tasks.at(xs, S.Task{own, S.Hand.runs{l}, S.Point.call{c}, es}, ys) : List<&2, S.Task>}, Task.goes(Some{i}, g, e, S.Said.ids(N.All.said(a)), cs, u, lo, S.Task{own, S.Hand.runs{l}, S.Point.call{c}, es}))))))))))

# a stop has no cells: there the first lane only collects, and goes on with a new walk
def Looks(w: Maybe<&2, S.Cells>, +t: N.Turn, +l: Nat, +i: N.Far, +a: S.All, +vs: List<&2, U32>, +u: Mm.Buffers) -> Data:
  match w:
    case Some{+cs}:
      Task.looks(t, l, i, a, cs, vs, u)
    case None{}:
      Unit
