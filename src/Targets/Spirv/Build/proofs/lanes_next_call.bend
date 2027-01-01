# A jump that ends a call: the state holds with the next call
# ===========================================================
#
# Before the turn the lane goes on with the call c, after it with the call e, and it is at the very start of e. So the walk of its task begins anew: no turn yet, and all that the lane sees of the memory is what is there now.
# This is one lemma for all jumps that end a call, also for the last one of a turn (e is Ss.Call.done{v}) and for the lane that comes to its call after it went back.
#
#   At.start    what the owner of a jump shows of the lane when it is at the start of e. The entries may be others than before (a jump may make offers, or drop the last one)
#   anew        so the lane goes on with e, as N.Lane.goes says it, with 0 turns
#   Own.next    the own half: from the clause of the task with c on the buffers before, that of the task with e on those after
#   Cells.next  the cells after the turn are free: the memory and the space of the lane are those at e, and it may have shown cells and made notes
#   Others      THE OTHER HALF, a premise here: when the clause of the own task holds, the rest of the state does. It is of the owner of ./lanes_saved.bend

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ./lanes_holds.bend as H
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/group.bend as Sl
import ../../Link/proofs/rel.bend as Lr
import ./lanes_words.bend as Lw
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/group.bend as G
import ./lanes_state.bend as S
import ./lanes_ticks.bend as Ti
import ./lanes_all.bend as Al
import ./lanes_now.bend as N
import ./lanes_sees.bend as Se
import ./lanes_pieces.bend as P
import ../../Machine/proofs/slice.bend as Sc
import ../../../../Compiler/Runtime/impl.bend as Rt
import ./lanes_main.bend as M
import ./lanes_boots.bend as Bo
import ./lanes_went.bend as We
import ./lanes_lane.bend as L
import ./lanes_helper_far.bend as Hf

# The lane at the start of a call
# -------------------------------

# u: the slice of the lane at the call, v: the one that it saved, which has the machine too. The save changes no memory, no array, no code, and of control not the status, and nothing from the registers on but what the lane keeps for itself
def Sees(+two: Nat, +u: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Sc.Buffer.same(u, v, 1), Gc.And(Sc.Buffer.same(u, v, 2), Sc.Buffer.same(u, v, 3))), Gc.And(S.Words.both(Nat.sub(Sl.Slice.links(two), 16n), u, 0, 16n, v, 0, 16n), Gc.And(N.Scan.same(u, v, two), {Me.Read(v, 0, 0) == Me.Read(u, 0, 0) : Maybe<&2, U32>})))

# what the slice and the call say of the arrays: a helper reads none (S.Arrays.at), also while the first lane has some
def Arrays.same(l: Nat, +u: Mm.Buffers, +v: Mm.Buffers) -> Data:
  match l:
    case 0n:
      Sc.Buffer.same(u, v, 2)
    case 1n+_:
      Unit

# Sees for the lane l
def Seen(+l: Nat, +two: Nat, +u: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Sc.Buffer.same(u, v, 1), Gc.And(Arrays.same(l, u, v), Sc.Buffer.same(u, v, 3))), Gc.And(S.Words.both(Nat.sub(Sl.Slice.links(two), 16n), u, 0, 16n, v, 0, 16n), Gc.And(N.Scan.same(u, v, two), {Me.Read(v, 0, 0) == Me.Read(u, 0, 0) : Maybe<&2, U32>})))

def arrays.same(l: Nat, +u: Mm.Buffers, +v: Mm.Buffers, e: Sc.Buffer.same(u, v, 2)) -> Arrays.same(l, u, v):
  match l:
    case 0n:
      e
    case 1n+_:
      Unit{}

def seen(+l: Nat, +two: Nat, +u: Mm.Buffers, +v: Mm.Buffers, h: Sees(two, u, v)) -> Seen(l, two, u, v):
  match h:
    case ((a, (b, c)), d):
      ((a, (arrays.same(l, u, v, b), c)), d)

# x: the machine, k: the word of the frames of e. m, ks: the memory of now, and the cells that are shown now. xs: the frames that the lane noted and that still wait, all as frames of e
def At.start(g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +cs: S.Cells, +s: S.Space, +m: H.Mem(), +ks: H.Spots(), +k: Nt.Wd, +x: S.Cpu, +u: Mm.Buffers, +v: Mm.Buffers) -> Data:
  match g:
    case N.Prog{_, +n, _, +top, +two, +ms}:
      Gc.And(Gc.And(N.Calls.in(u, two), Gc.And(S.Cpu.stands(x, v), Seen(l, two, u, v))), Gc.And(N.Call.at(n, ms, top, l, e, k, x, u, Se.Cells.seen(cs, m, ks), s), Gc.And(Gc.And(Se.Lane.memory(ks, cs, m), Se.Cap.now(l, s, v, two)),
        Gc.And(N.Noted.fine(xs, e, N.Entries.deep(es, S.Own.depth(own))), N.Task.words(own, e, k, es, xs, Nil{}, v, two, Se.Cells.seen(cs, m, ks), s)))))

# LAW: a walk of no turns
def Anew.law() -> Type:
  @+g: N.Prog -> @+l: Nat -> @+own: Maybe<&2, S.Own> -> @+e: Ss.Call -> @+es: List<&2, S.Entry> -> @+xs: List<&2, S.Noted> -> @+cs: S.Cells -> @+s: S.Space -> @+m: H.Mem() -> @+ks: H.Spots() -> @+k: Nt.Wd -> @+x: S.Cpu -> @+u: Mm.Buffers -> @+v: Mm.Buffers ->
    N.Helper.far(l, N.Prog.layout(g), u, ks, s) -> At.start(g, l, own, e, es, xs, cs, s, m, ks, k, x, u, v) -> N.Lane.goes(g, l, own, e, es, cs, s, v)

# The task
# --------

# as N.Task.goes, at the start of the call. ep: the epoch, said: the offers with a value
def Task.start(+g: N.Prog, +ep: U32, +said: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, +l: Nat, +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: List<&2, S.Entry>) -> Data:
  Gc.And(S.Records.at(es, cs), Hp.Ex(Mm.Buffers, v => Gc.And(S.View.of(bs, l, N.Prog.two(g), v), Gc.And(S.Link.is(v, N.Prog.two(g), G.At.epoch(), ep), Gc.And(Gc.And(S.Link.is(v, N.Prog.two(g), 17, S.Doing(l, own)), Gc.And(N.Own.place(own, v, N.Prog.two(g)), N.Ready.of(v, N.Prog.two(g), own, es, said))),
    Hp.Ex(S.Space, s => Gc.And({S.Spaces.of(N.Cells.lanes(cs), l) == Some{s} : Maybe<&2, S.Space>}, Hp.Ex(List<&2, S.Noted>, xs => Hp.Ex(H.Mem(), m => Hp.Ex(H.Spots(), ks => Hp.Ex(Nt.Wd, k => Hp.Ex(S.Cpu, x => Hp.Ex(Mm.Buffers, u => At.start(g, l, own, e, es, xs, cs, s, m, ks, k, x, u, v))))))))))))))

# the same, where the lane sees the memory and the shown cells of cs
def Task.now(+g: N.Prog, +ep: U32, +said: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, +l: Nat, +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: List<&2, S.Entry>) -> Data:
  Gc.And(S.Records.at(es, cs), Hp.Ex(Mm.Buffers, v => Gc.And(S.View.of(bs, l, N.Prog.two(g), v), Gc.And(S.Link.is(v, N.Prog.two(g), G.At.epoch(), ep), Gc.And(Gc.And(S.Link.is(v, N.Prog.two(g), 17, S.Doing(l, own)), Gc.And(N.Own.place(own, v, N.Prog.two(g)), N.Ready.of(v, N.Prog.two(g), own, es, said))),
    Hp.Ex(S.Space, s => Gc.And({S.Spaces.of(N.Cells.lanes(cs), l) == Some{s} : Maybe<&2, S.Space>}, Hp.Ex(List<&2, S.Noted>, xs => Hp.Ex(Nt.Wd, k => Hp.Ex(S.Cpu, x => Hp.Ex(Mm.Buffers, u => At.start(g, l, own, e, es, xs, cs, s, S.Cells.mem(cs), Se.Cells.shown(cs), k, x, u, v))))))))))))

def Runs(+l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>) -> S.Task:
  S.Task{own, S.Hand.runs{l}, S.Point.call{c}, es}

# LAW
def Task.law() -> Type:
  @+g: N.Prog -> @+ep: U32 -> @+said: List<&2, Nat> -> @+cs: S.Cells -> @+bs: Mm.Buffers -> @+l: Nat -> @+own: Maybe<&2, S.Own> -> @+e: Ss.Call -> @+es: List<&2, S.Entry> ->
    Hf.Held(N.Prog.layout(g), bs, cs) -> Task.start(g, ep, said, cs, bs, l, own, e, es) -> N.Task.goes(g, ep, said, cs, bs, Runs(l, own, e, es))

# The state
# ---------

def Prog.of(t: N.Turn) -> N.Prog:
  match t:
    case N.Turn{g, _, _, _, _, _}:
      g

# The notes ps are in m what they are in k, or one is a record in which a jump wrote its marks: then its frame and its value, the words 0 and 2, are as they were
def Notes.stay(ps: H.Spots(), +m: H.Mem(), +k: H.Mem()) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Gc.Spot{+a, +n}, rest}:
      Gc.And(Gc.Alt(N.Stay([Gc.Spot{a, n}], m, k), Gc.And({n == S.Record.words() : Nat}, N.Stay([Gc.Spot{a, 1n}, Gc.Spot{2n+a, 1n}], m, k))), Notes.stay(rest, m, k))

# From cs to ds: the lane l has the space s2 now, it has shown the cells js and made the notes ns, and where other lanes look the memory is as it was
def Cells.next(+l: Nat, +y: Rt.Layout, cs: S.Cells, +ds: S.Cells) -> Data:
  match cs:
    case S.Cells{+m, +shown, +notes, +ss}:
      Gc.And(S.Cells.fine(y, ds), Hp.Ex(H.Mem(), m2 => Hp.Ex(H.Spots(), js => Hp.Ex(H.Spots(), ns => Hp.Ex(S.Space, s2 =>
        Gc.And({ds == S.Cells{m2, List.append(&2, Gc.Spot, js, shown), List.append(&2, Gc.Spot, ns, notes), P.Lanes.put(ss, l, s2)} : S.Cells}, Gc.And(N.Stay(Con{Se.Bottom(), List.append(&2, Gc.Spot, shown, S.Spaces.spans(P.Lanes.less(ss, l), y))}, m2, m), Notes.stay(notes, m2, m))))))))

# the number of the first lane after it: at the start of a call it is 0 turns since then, and another lane leaves it
def Far.next(l: Nat, i: N.Far) -> N.Far:
  match l:
    case 0n:
      N.Far.on{False{}, 0n, False{}}
    case 1n+_:
      i

# what the owner of the jump shows of the own task: es before it, fs after it
def Own.next(+h: L.Here, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +e: Ss.Call, +fs: List<&2, S.Entry>, +u: Mm.Buffers, +w: Mm.Buffers, +i: N.Far) -> Type:
  @+ep: U32 -> @+said: List<&2, Nat> -> @+cs: S.Cells -> S.Cells.fine(N.Prog.layout(Prog.of(L.Here.t(h))), cs) -> N.Task.goes.far(Some{i}, Prog.of(L.Here.t(h)), ep, said, cs, u, Runs(L.Here.l(h), own, c, es)) ->
    Hp.Ex(S.Cells, ds => Gc.And(Cells.next(L.Here.l(h), N.Prog.layout(Prog.of(L.Here.t(h))), cs, ds), Gc.And(Hf.Held(N.Prog.layout(Prog.of(L.Here.t(h))), w, ds), Task.start(Prog.of(L.Here.t(h)), ep, said, ds, w, L.Here.l(h), own, e, fs))))

# the same as the state has it
def Own.goes(+h: L.Here, +t: S.Task, +t2: S.Task, +u: Mm.Buffers, +w: Mm.Buffers, +i: N.Far) -> Type:
  @+ep: U32 -> @+said: List<&2, Nat> -> @+cs: S.Cells -> S.Cells.fine(N.Prog.layout(Prog.of(L.Here.t(h))), cs) -> N.Task.goes.far(Some{i}, Prog.of(L.Here.t(h)), ep, said, cs, u, t) ->
    Hp.Ex(S.Cells, ds => Gc.And(Cells.next(L.Here.l(h), N.Prog.layout(Prog.of(L.Here.t(h))), cs, ds), N.Task.goes.far(Some{Far.next(L.Here.l(h), i)}, Prog.of(L.Here.t(h)), ep, said, ds, w, t2)))

# THE OTHER HALF. a, b: the state before and after, which differ in the own task only
def Others(+h: L.Here, +t: S.Task, +t2: S.Task, +a: S.All, +b: S.All, +u: Mm.Buffers, +w: Mm.Buffers, +i: N.Far) -> Type:
  Own.goes(h, t, t2, u, w, i) -> L.Open.far(Some{i}, L.Here.t(h), L.Here.l(h), L.Here.w0(h), a, u) -> L.Open.far(Some{Far.next(L.Here.l(h), i)}, L.Here.t(h), L.Here.l(h), L.Here.w0(h), b, w)

def With(+xs: List<&2, S.Task>, +t: S.Task, +ys: List<&2, S.Task>, +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>) -> S.All:
  S.All{Al.Tasks.at(xs, t, ys), ss, ck}

# what After.open says of the ghost a, and of the number i of the first lane
def Is(moved: Bool, +h: L.Here, +a: S.All, +i: N.Far, +u: Mm.Buffers) -> Type:
  N.Means(L.Here.t(h), a) & Gc.And(L.Open.far(Some{i}, L.Here.t(h), L.Here.l(h), L.Here.w0(h), a, u), Gc.And(M.Fits(L.Here.d(h), L.Here.two(h), M.Turn.w(L.Here.t(h)), u),
    Gc.And(Bo.Sizes(L.Here.bs(h), u), Gc.And(Gc.And(We.Near(L.Here.most(h), i), L.Walked(moved, L.Here.l(h), i)), L.Went.now(moved, L.Here.t(h), L.Here.l(h), We.Seen(L.Here.two(h), L.Here.a(h), L.Here.now(h)), We.Left(L.Here.most(h), L.Here.j(h)), L.Here.now(h), We.Seen(L.Here.two(h), a, u), We.Left(L.Here.most(h), i), u)))))

# LAW. u: the buffers when the lane saves before the turn; y: the lane after the turn, and w: its buffers when it saves there. i: the number of the first lane before it.
# Means is by Goes.far of ./lanes_far.bend, and Step is by the owner of the kind
def Next.law() -> Type:
  @moved: Bool -> @+h: L.Here -> @+y: Me.St -> @+w: Me.St -> @+u: Mm.Buffers -> @+xs: List<&2, S.Task> -> @+ys: List<&2, S.Task> -> @+ss: List<&2, S.Said> -> @+ck: Maybe<&2, Ss.Call> -> @+own: Maybe<&2, S.Own> ->
    @+c: Ss.Call -> @+es: List<&2, S.Entry> -> @+e: Ss.Call -> @+fs: List<&2, S.Entry> -> @+i: N.Far ->
      Is(moved, h, With(xs, Runs(L.Here.l(h), own, c, es), ys, ss, ck), i, u) ->
      Gc.And(L.Known(h, y), L.Stays(L.Lo.code(L.Here.l(h)), L.Here.n(h), y)) -> {L.Does(L.Save.code(), L.Here.n(h), y) == Some{w} : Maybe<&2, Me.St>} ->
      Own.next(h, own, c, es, e, fs, u, C.St.bs(w), i) ->
      Others(h, Runs(L.Here.l(h), own, c, es), Runs(L.Here.l(h), own, e, fs), With(xs, Runs(L.Here.l(h), own, c, es), ys, ss, ck), With(xs, Runs(L.Here.l(h), own, e, fs), ys, ss, ck), u, C.St.bs(w), i) ->
      N.Means(L.Here.t(h), With(xs, Runs(L.Here.l(h), own, e, fs), ys, ss, ck)) ->
      Gc.And(M.Fits(L.Here.d(h), L.Here.two(h), M.Turn.w(L.Here.t(h)), C.St.bs(w)), Bo.Sizes(u, C.St.bs(w))) ->
      @+ne: We.Near(L.Here.most(h), Far.next(L.Here.l(h), i)) -> We.Step(Nat.is_eq(L.Here.l(h), 0n), L.Here.t(h), We.Seen(L.Here.two(h), With(xs, Runs(L.Here.l(h), own, c, es), ys, ss, ck), u), We.Left(L.Here.most(h), i), u, We.Seen(L.Here.two(h), With(xs, Runs(L.Here.l(h), own, e, fs), ys, ss, ck), C.St.bs(w)), We.Left(L.Here.most(h), Far.next(L.Here.l(h), i)), C.St.bs(w)) ->
        L.Saved(True{}, h, y)

# The walk of no turns
# --------------------

def rest.refl(l: Nat, s: S.Space, +v: Mm.Buffers, +m: H.Mem(), +n: Lr.Nums, h: S.Arrays.at(l, n, v, m, s)) -> Se.Rest.both(l, s, v, v):
  match l s h:
    case 0n S.Space{_, _, _, +old, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{+q, Tuple{_, Tuple{_, Tuple{+z, _}}}}}}}:
      (Se.words.refl(4n, v, 1, 0n), ({==}, (U32.mul(U32.from_nat(q), 16384), (z, (z, Se.words.refl(Nat.sub(U32.to_nat(U32.mul(U32.from_nat(q), 16384)), Nat.double(old)), v, 1, Nat.double(old)))))))
    case 1n+_ _ _:
      Unit{}

def none.of(l: Nat, s: S.Space, +v: Mm.Buffers, +m: H.Mem(), +n: Lr.Nums, h: S.Arrays.at(l, n, v, m, s)) -> N.Arrays.none(l, v):
  match l h:
    case 0n _:
      Unit{}
    case 1n+_ Tuple{z, _}:
      z

def arrays(+n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +l: Nat, +e: Ss.Call, +k: Nt.Wd, x: S.Cpu, +v: Mm.Buffers, cs: S.Cells, +s: S.Space, h: N.Call.at(n, ms, top, l, e, k, x, v, cs, s)) -> S.Arrays.at(l, n, v, S.Cells.mem(cs), s):
  match x cs h:
    case S.Cpu{_, _, _, _, _} S.Cells{_, _, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+a, _}}}}}}}}}}}}:
      a

# no question is open
def calm(+n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +l: Nat, +e: Ss.Call, +k: Nt.Wd, x: S.Cpu, +v: Mm.Buffers, cs: S.Cells, +s: S.Space, h: N.Call.at(n, ms, top, l, e, k, x, v, cs, s)) -> S.Control.is(v, 0, 0):
  match x cs h:
    case S.Cpu{_, _, _, _, _} S.Cells{_, _, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{a, _}, _}}}}}}}}}}}}}}}:
      a

# a walk of no turns, where the status is 0
def status(l: Nat, +two: Nat, +u: Mm.Buffers, +v: Mm.Buffers, +a: S.Control.is(u, 0, 0), +e: {Me.Read(v, 0, 0) == Me.Read(u, 0, 0) : Maybe<&2, U32>}) -> N.Status.now(l, two, u, v):
  match l:
    case 0n:
      Inl{(a, Inl{Equal.trans(Maybe<&2, U32>, Me.Read(v, 0, 0), Me.Read(u, 0, 0), Some{0}, e, a)})}
    case 1n+_:
      Inl{a}

def vars(+x: S.Cpu, +two: U32, +v: Mm.Buffers) -> S.Vars.cpu(S.Cpu.vars(x, two), x):
  Ti.cpu(S.Cpu.vars(x, two), x, two, v, Ti.start(x, two, v))

def rest.seen(l: Nat, +s: S.Space, +u: Mm.Buffers, +v: Mm.Buffers, +e: Sc.Buffer.same(u, v, 1), f: Arrays.same(l, u, v), h: Se.Rest.both(l, s, u, u)) -> Se.Rest.both(l, s, u, v):
  match l f:
    case 0n +f:
      Se.rest.moved(0n, s, u, u, v, e, f, h)
    case 1n+_ _:
      Unit{}

def held.seen(+l: Nat, +y: Rt.Layout, +ks: H.Spots(), +cs: S.Cells, +s: S.Space, +m: H.Mem(), +u: Mm.Buffers, +v: Mm.Buffers, +two: Nat, +e: Sc.Buffer.same(u, v, 1), f: Arrays.same(l, u, v), g: Sc.Buffer.same(u, v, 3), w: S.Words.both(Nat.sub(Sl.Slice.links(two), 16n), u, 0, 16n, v, 0, 16n), me: Se.Lane.memory(ks, cs, m), cp: Se.Cap.now(l, s, v, two), h: Se.Lane.view(l, y, ks, s, u, u, two)) ->
  Se.Lane.held(l, y, ks, cs, s, m, u, v, two):
  match h:
    case (b, (c, (d, _))):
      ((me, cp), (Se.spots.moved(Con{Se.Bottom(), ks}, u, u, v, e, b), (Se.spots.moved(S.Space.spans(y, s), u, u, v, e, c), (rest.seen(l, s, u, v, e, f, d), (g, w)))))

# the lane has noted no more than there is room for
def room(cs: S.Cells, +own: Maybe<&2, S.Own>, +e: Ss.Call, +k: Nt.Wd, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +v: Mm.Buffers, +two: Nat, +m: H.Mem(), +ks: H.Spots(), +s: S.Space, h: N.Task.words(own, e, k, es, xs, Nil{}, v, two, Se.Cells.seen(cs, m, ks), s)) -> Gc.Le(Nat.add(N.Task.count(own, es, xs), 0n), 24n):
  match cs h:
    case S.Cells{_, _, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, le}}}}, _}}}}}}:
      %Equal.sym(Nat, Nat.add(N.Task.count(own, es, xs), 0n), N.Task.count(own, es, xs), K.add.zero(N.Task.count(own, es, xs))) : Gc.Le(_, 24n)
      le

def walk(g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +cs: S.Cells, +s: S.Space, +m: H.Mem(), +ks: H.Spots(), +k: Nt.Wd, +x: S.Cpu, +u: Mm.Buffers, +v: Mm.Buffers, fa: N.Helper.far(l, N.Prog.layout(g), u, ks, s), h: At.start(g, l, own, e, es, xs, cs, s, m, ks, k, x, u, v)) -> N.Lane.goes(g, l, own, e, es, cs, s, v):
  match g fa h:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} fa Tuple{Tuple{+sc, Tuple{+cp, Tuple{Tuple{+e1, Tuple{+e2, +e3}}, Tuple{+cb, Tuple{+sm, +wz}}}}}, Tuple{+ca, Tuple{Tuple{+me, +kp}, Tuple{+nf, +tw}}}}:
      +mm = S.Cells.mem(Se.Cells.seen(cs, m, ks))
      +a = {arrays(n, ms, top, l, e, k, x, u, Se.Cells.seen(cs, m, ks), s, ca) : S.Arrays.at(l, n, u, S.Cells.mem(Se.Cells.seen(cs, m, ks)), s)}
      +view = {(Se.spots.refl(Con{Se.Bottom(), ks}, u), (Se.spots.refl(S.Space.spans(y, s), u), (rest.refl(l, s, u, mm, n, a), ({==}, Se.words.refl(Nat.sub(Sl.Slice.links(two), 16n), u, 0, 16n))))) : Se.Lane.view(l, y, ks, s, u, u, two)}
      (x, (x, (u, (u, (m, (ks, (0n, (Nil{}, (k, (False{}, (False{}, (Inl{{==}}, (((sc, fa), ca), (({==}, ({==}, (vars(x, Gr.U(two), u), {==}))), ((cp, ((status(l, two, u, v, calm(n, ms, top, l, e, k, x, u, Se.Cells.seen(cs, m, ks), s, ca), wz), Inl{{==}}), none.of(l, s, u, mm, n, a))),
        (xs, (Nil{}, (u, (nf, ((Nil{}, {==}), (({==}, room(cs, own, e, k, es, xs, v, two, m, ks, s, tw)), ((held.seen(l, y, ks, cs, s, m, u, v, two, e1, e2, e3, cb, me, kp, view), sm), tw))))))))))))))))))))))

# LAW
def anew() -> Anew.law():
  +g => +l => +own => +e => +es => +xs => +cs => +s => +m => +ks => +k => +x => +u => +v => fa => h => walk(g, l, own, e, es, xs, cs, s, m, ks, k, x, u, v, fa, h)

# the same with the number of the first lane
def walk.far(+i: N.Far, g: N.Prog, l: Nat, +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +cs: S.Cells, +s: S.Space, +m: H.Mem(), +ks: H.Spots(), +k: Nt.Wd, +x: S.Cpu, +u: Mm.Buffers, +v: Mm.Buffers, fa: N.Helper.far(l, N.Prog.layout(g), u, ks, s), h: At.start(g, l, own, e, es, xs, cs, s, m, ks, k, x, u, v)) -> N.Lane.goes.far(Some{Far.next(l, i)}, g, l, own, e, es, cs, s, v):
  match g l fa h:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} 0n fa Tuple{Tuple{+sc, Tuple{+cp, Tuple{Tuple{+e1, Tuple{+e2, +e3}}, Tuple{+cb, Tuple{+sm, +wz}}}}}, Tuple{+ca, Tuple{Tuple{+me, +kp}, Tuple{+nf, +tw}}}}:
      +mm = S.Cells.mem(Se.Cells.seen(cs, m, ks))
      +a = {arrays(n, ms, top, 0n, e, k, x, u, Se.Cells.seen(cs, m, ks), s, ca) : S.Arrays.at(0n, n, u, S.Cells.mem(Se.Cells.seen(cs, m, ks)), s)}
      +view = {(Se.spots.refl(Con{Se.Bottom(), ks}, u), (Se.spots.refl(S.Space.spans(y, s), u), (rest.refl(0n, s, u, mm, n, a), ({==}, Se.words.refl(Nat.sub(Sl.Slice.links(two), 16n), u, 0, 16n))))) : Se.Lane.view(0n, y, ks, s, u, u, two)}
      (x, (x, (u, (u, (m, (ks, (0n, (Nil{}, (k, (False{}, (False{}, ({==}, (Inl{{==}}, (((sc, fa), ca), (({==}, ({==}, (vars(x, Gr.U(two), u), {==}))), ((cp, ((status(0n, two, u, v, calm(n, ms, top, 0n, e, k, x, u, Se.Cells.seen(cs, m, ks), s, ca), wz), Inl{{==}}), none.of(0n, s, u, mm, n, a))),
        (xs, (Nil{}, (u, (nf, ((Nil{}, {==}), (({==}, room(cs, own, e, k, es, xs, v, two, m, ks, s, tw)), ((held.seen(0n, y, ks, cs, s, m, u, v, two, e1, e2, e3, cb, me, kp, view), sm), tw)))))))))))))))))))))))
    case N.Prog{+bs, +n, +y, +top, +two, +ms} 1n+(+q) fa Tuple{Tuple{+sc, Tuple{+cp, Tuple{Tuple{+e1, Tuple{+e2, +e3}}, Tuple{+cb, Tuple{+sm, +wz}}}}}, Tuple{+ca, Tuple{Tuple{+me, +kp}, Tuple{+nf, +tw}}}}:
      +mm = S.Cells.mem(Se.Cells.seen(cs, m, ks))
      +a = {arrays(n, ms, top, 1n+q, e, k, x, u, Se.Cells.seen(cs, m, ks), s, ca) : S.Arrays.at(1n+q, n, u, S.Cells.mem(Se.Cells.seen(cs, m, ks)), s)}
      +view = {(Se.spots.refl(Con{Se.Bottom(), ks}, u), (Se.spots.refl(S.Space.spans(y, s), u), (rest.refl(1n+q, s, u, mm, n, a), ({==}, Se.words.refl(Nat.sub(Sl.Slice.links(two), 16n), u, 0, 16n))))) : Se.Lane.view(1n+q, y, ks, s, u, u, two)}
      (x, (x, (u, (u, (m, (ks, (0n, (Nil{}, (k, (False{}, (False{}, (Inl{{==}}, (((sc, fa), ca), (({==}, ({==}, (vars(x, Gr.U(two), u), {==}))), ((cp, ((status(1n+q, two, u, v, calm(n, ms, top, 1n+q, e, k, x, u, Se.Cells.seen(cs, m, ks), s, ca), wz), Inl{{==}}), none.of(1n+q, s, u, mm, n, a))),
        (xs, (Nil{}, (u, (nf, ((Nil{}, {==}), (({==}, room(cs, own, e, k, es, xs, v, two, m, ks, s, tw)), ((held.seen(1n+q, y, ks, cs, s, m, u, v, two, e1, e2, e3, cb, me, kp, view), sm), tw))))))))))))))))))))))

def far.at(g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +cs: S.Cells, +s: S.Space, +m: H.Mem(), +ks: H.Spots(), +k: Nt.Wd, +x: S.Cpu, +u: Mm.Buffers, +v: Mm.Buffers, +bs: Mm.Buffers,
  vo: S.View.of(bs, l, N.Prog.two(g), v), +sp: {S.Spaces.of(N.Cells.lanes(cs), l) == Some{s} : Maybe<&2, S.Space>}, re: Hf.Held(N.Prog.layout(g), bs, cs), h: At.start(g, l, own, e, es, xs, cs, s, m, ks, k, x, u, v)) -> N.Helper.far(l, N.Prog.layout(g), u, ks, s):
  match g vo re h:
    case N.Prog{_, _, +y, _, _, _} Tuple{_, Tuple{_, Tuple{+a, _}}} re Tuple{Tuple{_, Tuple{_, Tuple{Tuple{+b, _}, _}}}, Tuple{_, Tuple{Tuple{Tuple{mr, _}, _}, _}}}:
      Hf.far(y, cs, bs, l, u, ks, s, Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(u, 1), Mm.Buffers.at(v, 1), Mm.Buffers.at(bs, 1), b, a), mr, sp, re)

def goes(+g: N.Prog, +ep: U32, +said: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, +l: Nat, +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: List<&2, S.Entry>, re: Hf.Held(N.Prog.layout(g), bs, cs), h: Task.start(g, ep, said, cs, bs, l, own, e, es)) -> N.Task.goes(g, ep, said, cs, bs, Runs(l, own, e, es)):
  match h:
    case Tuple{rc, Tuple{+v, Tuple{+vo, Tuple{ek, Tuple{ow, Tuple{+s, Tuple{+sp, Tuple{+xs, Tuple{+m, Tuple{+ks, Tuple{+k, Tuple{+x, Tuple{+u, +at}}}}}}}}}}}}}:
      (rc, (v, (vo, (ek, (ow, (s, (sp, Inl{walk(g, l, own, e, es, xs, cs, s, m, ks, k, x, u, v, far.at(g, l, own, e, es, xs, cs, s, m, ks, k, x, u, v, bs, vo, sp, re, at), at)})))))))

# LAW
def task() -> Task.law():
  +g => +ep => +said => +cs => +bs => +l => +own => +e => +es => re => h => goes(g, ep, said, cs, bs, l, own, e, es, re, h)

def goes.far(+i: N.Far, +g: N.Prog, +ep: U32, +said: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, +l: Nat, +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: List<&2, S.Entry>, re: Hf.Held(N.Prog.layout(g), bs, cs), h: Task.start(g, ep, said, cs, bs, l, own, e, es)) -> N.Task.goes.far(Some{Far.next(l, i)}, g, ep, said, cs, bs, Runs(l, own, e, es)):
  match h:
    case Tuple{rc, Tuple{+v, Tuple{+vo, Tuple{ek, Tuple{ow, Tuple{+s, Tuple{+sp, Tuple{+xs, Tuple{+m, Tuple{+ks, Tuple{+k, Tuple{+x, Tuple{+u, +at}}}}}}}}}}}}}:
      (rc, (v, (vo, (ek, (ow, (s, (sp, Inl{walk.far(i, g, l, own, e, es, xs, cs, s, m, ks, k, x, u, v, far.at(g, l, own, e, es, xs, cs, s, m, ks, k, x, u, v, bs, vo, sp, re, at), at)})))))))

def goes.at(+i: N.Far, +h: L.Here, +ep: U32, +said: List<&2, Nat>, +cs: S.Cells, +own: Maybe<&2, S.Own>, +e: Ss.Call, +fs: List<&2, S.Entry>, +w: Mm.Buffers,
  k: Hp.Ex(S.Cells, ds => Gc.And(Cells.next(L.Here.l(h), N.Prog.layout(Prog.of(L.Here.t(h))), cs, ds), Gc.And(Hf.Held(N.Prog.layout(Prog.of(L.Here.t(h))), w, ds), Task.start(Prog.of(L.Here.t(h)), ep, said, ds, w, L.Here.l(h), own, e, fs))))) ->
    Hp.Ex(S.Cells, ds => Gc.And(Cells.next(L.Here.l(h), N.Prog.layout(Prog.of(L.Here.t(h))), cs, ds), N.Task.goes.far(Some{Far.next(L.Here.l(h), i)}, Prog.of(L.Here.t(h)), ep, said, ds, w, Runs(L.Here.l(h), own, e, fs)))):
  (+ds, (a, (r, b))) = k
  (ds, (a, goes.far(i, Prog.of(L.Here.t(h)), ep, said, ds, w, L.Here.l(h), own, e, fs, r, b)))

def goes.on(+i: N.Far, +h: L.Here, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +e: Ss.Call, +fs: List<&2, S.Entry>, +u: Mm.Buffers, +w: Mm.Buffers, k: Own.next(h, own, c, es, e, fs, u, w, i)) -> Own.goes(h, Runs(L.Here.l(h), own, c, es), Runs(L.Here.l(h), own, e, fs), u, w, i):
  +ep => +said => +cs => f => a => goes.at(i, h, ep, said, cs, own, e, fs, w, k(ep, said, cs, f, a))

# The state
# ---------

def went(moved: Bool, l: Nat, +t: N.Turn, +a: S.All, +r: Nat, +bs: Mm.Buffers, +b: S.All, +q: Nat, +u: Mm.Buffers, +c: S.All, +i: Nat, +v: Mm.Buffers, h: L.Went.now(moved, t, l, a, r, bs, b, q, u), k: We.Step(Nat.is_eq(l, 0n), t, b, q, u, c, i, v)) -> We.Went(t, l, a, r, bs, c, i, v):
  match moved l h:
    case True{} 0n h:
      We.first.then(0n, t, a, r, bs, b, q, u, c, i, v, h, We.one(True{}, t, b, q, u, c, i, v, k))
    case True{} 1n+(+p) h:
      We.other.then(p, t, a, r, bs, b, q, u, c, i, v, h, We.one(False{}, t, b, q, u, c, i, v, k))
    case False{} 0n Inl{h}:
      We.first.then(0n, t, a, r, bs, b, q, u, c, i, v, h, We.one(True{}, t, b, q, u, c, i, v, k))
    case False{} 0n Inr{h}:
      We.then.first(0n, t, a, r, bs, b, q, u, c, i, v, h, We.one(True{}, t, b, q, u, c, i, v, k))
    case False{} 1n+(+p) Inl{h}:
      We.other.then(p, t, a, r, bs, b, q, u, c, i, v, h, We.one(False{}, t, b, q, u, c, i, v, k))
    case False{} 1n+(+p) Inr{h}:
      We.other.then(p, t, a, r, bs, b, q, u, c, i, v, h, We.one(False{}, t, b, q, u, c, i, v, k))

def Mu() -> Data:
  Maybe<&2, U32>

def sizes(+a: Mm.Buffers, +b: Mm.Buffers, +c: Mm.Buffers, h: Bo.Sizes(a, b), k: Bo.Sizes(b, c)) -> Bo.Sizes(a, c):
  match h k:
    case Tuple{h0, Tuple{h1, Tuple{h2, h3}}} Tuple{k0, Tuple{k1, Tuple{k2, k3}}}:
      (Equal.trans(Mu(), W.Size(c, 0), W.Size(b, 0), W.Size(a, 0), k0, h0), (Equal.trans(Mu(), W.Size(c, 1), W.Size(b, 1), W.Size(a, 1), k1, h1), (Equal.trans(Mu(), W.Size(c, 2), W.Size(b, 2), W.Size(a, 2), k2, h2), Equal.trans(Mu(), W.Size(c, 3), W.Size(b, 3), W.Size(a, 3), k3, h3))))

def walked(l: Nat, i: N.Far) -> L.Walked(True{}, l, Far.next(l, i)):
  match l i:
    case 0n _:
      {==}
    case 1n+_ _:
      Unit{}

def saved(moved: Bool, +h: L.Here, +y: Me.St, +w: Me.St, +u: Mm.Buffers, +xs: List<&2, S.Task>, +ys: List<&2, S.Task>, +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +e: Ss.Call, +fs: List<&2, S.Entry>, +i: N.Far,
  aa: Is(moved, h, With(xs, Runs(L.Here.l(h), own, c, es), ys, ss, ck), i, u), kn: Gc.And(L.Known(h, y), L.Stays(L.Lo.code(L.Here.l(h)), L.Here.n(h), y)), sv: {L.Does(L.Save.code(), L.Here.n(h), y) == Some{w} : Maybe<&2, Me.St>}, nx: Own.next(h, own, c, es, e, fs, u, C.St.bs(w), i),
  ot: Others(h, Runs(L.Here.l(h), own, c, es), Runs(L.Here.l(h), own, e, fs), With(xs, Runs(L.Here.l(h), own, c, es), ys, ss, ck), With(xs, Runs(L.Here.l(h), own, e, fs), ys, ss, ck), u, C.St.bs(w), i), me: N.Means(L.Here.t(h), With(xs, Runs(L.Here.l(h), own, e, fs), ys, ss, ck)), fi: Gc.And(M.Fits(L.Here.d(h), L.Here.two(h), M.Turn.w(L.Here.t(h)), C.St.bs(w)), Bo.Sizes(u, C.St.bs(w))),
  +ne: We.Near(L.Here.most(h), Far.next(L.Here.l(h), i)), st: We.Step(Nat.is_eq(L.Here.l(h), 0n), L.Here.t(h), We.Seen(L.Here.two(h), With(xs, Runs(L.Here.l(h), own, c, es), ys, ss, ck), u), We.Left(L.Here.most(h), i), u, We.Seen(L.Here.two(h), With(xs, Runs(L.Here.l(h), own, e, fs), ys, ss, ck), C.St.bs(w)), We.Left(L.Here.most(h), Far.next(L.Here.l(h), i)), C.St.bs(w))) -> L.Saved(True{}, h, y):
  match aa fi:
    case Tuple{_, Tuple{op, Tuple{_, Tuple{sz, Tuple{_, we}}}}} Tuple{fit, sz2}:
      (kn, (w, (sv, (With(xs, Runs(L.Here.l(h), own, e, fs), ys, ss, ck), (Far.next(L.Here.l(h), i), (me, (ot(goes.on(i, h, own, c, es, e, fs, u, C.St.bs(w), nx), op), (fit, (sizes(L.Here.bs(h), u, C.St.bs(w), sz, sz2), ((ne, walked(L.Here.l(h), i)), went(moved, L.Here.l(h), L.Here.t(h), We.Seen(L.Here.two(h), L.Here.a(h), L.Here.now(h)), We.Left(L.Here.most(h), L.Here.j(h)), L.Here.now(h), We.Seen(L.Here.two(h), With(xs, Runs(L.Here.l(h), own, c, es), ys, ss, ck), u), We.Left(L.Here.most(h), i), u, We.Seen(L.Here.two(h), With(xs, Runs(L.Here.l(h), own, e, fs), ys, ss, ck), C.St.bs(w)), We.Left(L.Here.most(h), Far.next(L.Here.l(h), i)), C.St.bs(w), we, st)))))))))))

# LAW
def next() -> Next.law():
  moved => +h => +y => +w => +u => +xs => +ys => +ss => +ck => +own => +c => +es => +e => +fs => +i => aa => kn => sv => nx => ot => me => fi => +ne => st => saved(moved, h, y, w, u, xs, ys, ss, ck, own, c, es, e, fs, i, aa, kn, sv, nx, ot, me, fi, ne, st)
