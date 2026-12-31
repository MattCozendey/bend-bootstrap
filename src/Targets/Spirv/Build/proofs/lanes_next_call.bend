# A jump that ends a call: the state holds with the next call
# ===========================================================
#
# Before the turn the lane goes on with the call c, after it with the call e, and it is at the very start of e. So the walk of its task begins anew: no turn yet, and all that the lane sees of the memory is what is there now.
# This is one lemma for all jumps that end a call, also for the last one of a turn (e is Ss.Call.done{v}) and for the lane that comes to its call after it went back.
#
#   At.start    what the owner of a jump shows of the lane when it is at the start of e. The entries may be others than before (a jump may make offers, or drop the last one)
#   anew        so the lane goes on with e, as N.Lane.goes says it, with 0 turns
#   Own.next    the own half: from the clause of the task with c on the buffers before, that of the task with e on those after
#   Others      THE OTHER HALF, a premise here: when the clause of the own task holds, the rest of the state does. It is of the owner of ./lanes_saved.bend

import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ./lanes_holds.bend as H
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/group.bend as G
import ./lanes_state.bend as S
import ./lanes_all.bend as Al
import ./lanes_now.bend as N
import ./lanes_sees.bend as Se
import ./lanes_main.bend as M
import ./lanes_boots.bend as Bo
import ./lanes_went.bend as We
import ./lanes_lane.bend as L

# The lane at the start of a call
# -------------------------------

# v: the slice of the lane, x: its machine, k: the word of the frames of e. m, ks: the memory of now, and the cells that are shown now. xs: the frames that the lane noted and that still wait, all as frames of e
def At.start(g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +cs: S.Cells, +s: S.Space, +m: H.Mem(), +ks: H.Spots(), +k: Nt.Wd, +x: S.Cpu, +v: Mm.Buffers) -> Data:
  match g:
    case N.Prog{_, +n, _, +top, +two, +ms}:
      Gc.And(Gc.And(N.Scan.none(v, two), S.Cpu.saved(x, v)), Gc.And(N.Call.at(n, ms, top, l, e, k, x, v, Se.Cells.seen(cs, m, ks), s), Gc.And(Se.Lane.memory(ks, cs, m),
        Gc.And(N.Noted.fine(xs, e, N.Entries.deep(es, S.Own.depth(own))), N.Task.words(own, e, k, es, xs, Nil{}, v, two, Se.Cells.seen(cs, m, ks), s)))))

# LAW: a walk of no turns
def Anew.law() -> Type:
  @+g: N.Prog -> @+l: Nat -> @+own: Maybe<&2, S.Own> -> @+e: Ss.Call -> @+es: List<&2, S.Entry> -> @+xs: List<&2, S.Noted> -> @+cs: S.Cells -> @+s: S.Space -> @+m: H.Mem() -> @+ks: H.Spots() -> @+k: Nt.Wd -> @+x: S.Cpu -> @+v: Mm.Buffers ->
    At.start(g, l, own, e, es, xs, cs, s, m, ks, k, x, v) -> N.Lane.goes(g, l, own, e, es, cs, s, v)

# The task
# --------

# as N.Task.goes, at the start of the call. ep: the epoch, said: the offers with a value
def Task.start(+g: N.Prog, +ep: U32, +said: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, +l: Nat, +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: List<&2, S.Entry>) -> Data:
  Gc.And(S.Records.at(es, cs), Hp.Ex(Mm.Buffers, v => Gc.And(S.View.of(bs, l, N.Prog.two(g), v), Gc.And(S.Link.is(v, N.Prog.two(g), G.At.epoch(), ep), Gc.And(Gc.And(S.Link.is(v, N.Prog.two(g), 17, S.Doing(l, own)), Gc.And(N.Own.place(own, v, N.Prog.two(g)), N.Ready.of(v, N.Prog.two(g), own, es, said))),
    Hp.Ex(S.Space, s => Gc.And({S.Spaces.of(N.Cells.lanes(cs), l) == Some{s} : Maybe<&2, S.Space>}, Hp.Ex(List<&2, S.Noted>, xs => Hp.Ex(H.Mem(), m => Hp.Ex(H.Spots(), ks => Hp.Ex(Nt.Wd, k => Hp.Ex(S.Cpu, x => At.start(g, l, own, e, es, xs, cs, s, m, ks, k, x, v)))))))))))))

def Runs(+l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>) -> S.Task:
  S.Task{own, S.Hand.runs{l}, S.Point.call{c}, es}

# LAW
def Task.law() -> Type:
  @+g: N.Prog -> @+ep: U32 -> @+said: List<&2, Nat> -> @+cs: S.Cells -> @+bs: Mm.Buffers -> @+l: Nat -> @+own: Maybe<&2, S.Own> -> @+e: Ss.Call -> @+es: List<&2, S.Entry> ->
    Task.start(g, ep, said, cs, bs, l, own, e, es) -> N.Task.goes(g, ep, said, cs, bs, Runs(l, own, e, es))

# The state
# ---------

def Prog.of(t: N.Turn) -> N.Prog:
  match t:
    case N.Turn{g, _, _, _, _, _}:
      g

# what the owner of the jump shows of the own task: es before it, fs after it
def Own.next(+h: L.Here, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +e: Ss.Call, +fs: List<&2, S.Entry>, +u: Mm.Buffers, +w: Mm.Buffers) -> Type:
  @+ep: U32 -> @+said: List<&2, Nat> -> @+cs: S.Cells -> N.Task.goes(Prog.of(L.Here.t(h)), ep, said, cs, u, Runs(L.Here.l(h), own, c, es)) -> Task.start(Prog.of(L.Here.t(h)), ep, said, cs, w, L.Here.l(h), own, e, fs)

# the same as the state has it
def Own.goes(+h: L.Here, +t: S.Task, +t2: S.Task, +u: Mm.Buffers, +w: Mm.Buffers) -> Type:
  @+ep: U32 -> @+said: List<&2, Nat> -> @+cs: S.Cells -> N.Task.goes(Prog.of(L.Here.t(h)), ep, said, cs, u, t) -> N.Task.goes(Prog.of(L.Here.t(h)), ep, said, cs, w, t2)

# THE OTHER HALF. a, b: the state before and after, which differ in the own task only
def Others(+h: L.Here, +t: S.Task, +t2: S.Task, +a: S.All, +b: S.All, +u: Mm.Buffers, +w: Mm.Buffers) -> Type:
  Own.goes(h, t, t2, u, w) -> L.Open(L.Here.t(h), L.Here.l(h), L.Here.w0(h), a, u) -> L.Open(L.Here.t(h), L.Here.l(h), L.Here.w0(h), b, w)

def With(+xs: List<&2, S.Task>, +t: S.Task, +ys: List<&2, S.Task>, +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>) -> S.All:
  S.All{Al.Tasks.at(xs, t, ys), ss, ck}

# what After.open says of the ghost a, and of i turns that the first lane has left
def Is(moved: Bool, +h: L.Here, +a: S.All, +i: Nat, +u: Mm.Buffers) -> Type:
  N.Means(L.Here.t(h), a) & Gc.And(L.Open(L.Here.t(h), L.Here.l(h), L.Here.w0(h), a, u), Gc.And(M.Fits(L.Here.d(h), L.Here.two(h), M.Turn.w(L.Here.t(h)), u),
    Gc.And(Bo.Sizes(L.Here.bs(h), u), Gc.And(We.Since(L.Here.t(h), L.Here.most(h), a, i, u), L.Went.now(moved, L.Here.t(h), L.Here.l(h), L.Here.a(h), L.Here.j(h), L.Here.bs(h), a, i, u)))))

# LAW. u: the buffers when the lane saves before the turn; y: the lane after the turn, and w: its buffers when it saves there. i, j: how many turns the first lane has left, before and after.
# Means is by Goes.far of ./lanes_far.bend, and Since and Step are the count of the turns: the owner of the kind has both
def Next.law() -> Type:
  @moved: Bool -> @+h: L.Here -> @+y: Me.St -> @+w: Me.St -> @+u: Mm.Buffers -> @+xs: List<&2, S.Task> -> @+ys: List<&2, S.Task> -> @+ss: List<&2, S.Said> -> @+ck: Maybe<&2, Ss.Call> -> @+own: Maybe<&2, S.Own> ->
    @+c: Ss.Call -> @+es: List<&2, S.Entry> -> @+e: Ss.Call -> @+fs: List<&2, S.Entry> -> @+i: Nat -> @+j: Nat ->
      Is(moved, h, With(xs, Runs(L.Here.l(h), own, c, es), ys, ss, ck), i, u) ->
      Gc.And(L.Known(h, y), L.Stays(L.Lo.code(L.Here.l(h)), L.Here.n(h), y)) -> {L.Does(L.Save.code(), L.Here.n(h), y) == Some{w} : Maybe<&2, Me.St>} ->
      Own.next(h, own, c, es, e, fs, u, C.St.bs(w)) ->
      Others(h, Runs(L.Here.l(h), own, c, es), Runs(L.Here.l(h), own, e, fs), With(xs, Runs(L.Here.l(h), own, c, es), ys, ss, ck), With(xs, Runs(L.Here.l(h), own, e, fs), ys, ss, ck), u, C.St.bs(w)) ->
      N.Means(L.Here.t(h), With(xs, Runs(L.Here.l(h), own, e, fs), ys, ss, ck)) ->
      Gc.And(M.Fits(L.Here.d(h), L.Here.two(h), M.Turn.w(L.Here.t(h)), C.St.bs(w)), Bo.Sizes(u, C.St.bs(w))) ->
      Gc.And(We.Since(L.Here.t(h), L.Here.most(h), With(xs, Runs(L.Here.l(h), own, e, fs), ys, ss, ck), j, C.St.bs(w)),
        We.Step(Nat.is_eq(L.Here.l(h), 0n), L.Here.t(h), With(xs, Runs(L.Here.l(h), own, c, es), ys, ss, ck), i, u, With(xs, Runs(L.Here.l(h), own, e, fs), ys, ss, ck), j, C.St.bs(w))) ->
        L.Saved(True{}, h, y)
