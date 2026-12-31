import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../../../Shared/proofs/u32_group.bend as Gr
import ./lanes_block.bend as Bl
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_program.bend as Pr
import ./lanes_quits.bend as Qt
import ./lanes_track.bend as Tr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/proofs/passes.bend as Ps
import ../../../../Compiler/Native/proofs/hop.bend as Ho
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/checked_passes.bend as Pc
import ../../../../Compiler/Native/proofs/checked_hop.bend as Hc
import ../../Link/proofs/state.bend as St
import ../../../../Shared/proofs/nums.bend as Nu

# The way of a lane to its next call
# ==================================
#
# This is the text of Turns.law on which a lane is built, in place of the one in ./lanes_block.bend and of Quits.law in ./lanes_quits.bend. What those did not say:
# - the walk goes by a schedule: what the machine does at each step, and what the host puts. A lane has made some steps since its call, and the law speaks of the way that goes on from there, not of some way with other answers;
# - the answers oks of the engine in Native come from the schedule, and are the same for all calls d that the run comes to;
# - the buffer 3 has the program;
# - the engine e has as many pages as the program of the first lane counts. With more in e, Native makes a cell where the machine asks the host, who may refuse. What is asked here of c is there at d again;
# - the forks that the lane pushed wait at d only when d is the NEXT call. A run comes to more calls than one: when c pushes a fork and the next call returns at once, the frame of this fork is gone at the call after it. So Nexts.all says it, for a run with
#   no new frame before the last function on the way (Next.call, about Native alone). There a lane with a fork is at no start of a function before d either.
# The way is Track of ./lanes_track.bend: the acts say all that a turn does not fix, so the same acts come to the same place.

# one schedule goes on where the other one ends
def Along(+as: Tr.Acts(), +bs: Tr.Acts()) -> Data:
  Hp.Ex(Tr.Acts(), r => Gc.Alt({as == List.append(&2, Tr.Act, bs, r) : Tr.Acts()}, {bs == List.append(&2, Tr.Act, as, r) : Tr.Acts()}))

# The premises
# ------------

# the engine e of Native fits to the slice v: its pages are those that the program counts (the word 32 of control; what the host gave is in the word 34, and may be more), and it stops where the host does, at the most pages
# of all. A lane other than the first one has only its piece (Far.eng of ./lanes_block.bend), and there Lane.tight says it
def Engine.is(l: Nat, +v: Mm.Buffers, +e: Hp.Eng) -> Data:
  match l:
    case 0n:
      Gc.And(St.Counts(v, 1, Nu.n16(), Hp.Eng.pages(e)), {Hp.Eng.max(e) == N.Pages.most() : Nat})
    case 1n+_:
      Unit

def Eng.with(e: Hp.Eng, +oks: List<&2, Bool>) -> Hp.Eng:
  match e:
    case Hp.Eng{p, m, _}:
      Hp.Eng{p, m, oks}

def Prog.has(g: N.Prog, +x: Ss.Fix, +v: Mm.Buffers) -> Data:
  match g:
    case N.Prog{+bs, +n, +y, +top, +two, +ms}:
      Pr.Loaded(x, bs, n, y, top, two, ms, v)

# The lane l stands at the call c, in the function o with the words ws: the first word of its code comes next, on the machine z with the slice v. e: the engine of Native, but for its answers
def Stands(+g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go) -> Data:
  Hp.Ex(Nt.Wd, w => Gc.And({N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}, Gc.And(N.Prog.calls(g, l, c, w, z, v, cs, s), Gc.And(Bl.Where.is(l, N.Prog.layout(g), cs, s, p), Gc.And(Bl.Lane.tight(x, p, Bl.Space.here(s, S.Cells.mem(cs), e), zs),
    Gc.And(Bl.Lane.all(p, Bl.Space.here(s, S.Cells.mem(cs), e), Ss.Call.trees(c), ws), Gc.And(Gc.And({Ss.Go.fn(o) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>}, {Ss.Go.suits(o, c) == True{} : Bool}), Gc.And(Prog.has(g, x, v), Engine.is(l, v, e)))))))))

# The next call, in Native
# ------------------------
#
# A code makes its frames in the last function before the next call: a function that starts again after a collection, and Rt.eval, Rt.apply and Rt.call when they go over into one another, make none. The run that keeps a rule
# (../../../../Compiler/Native/proofs/checked.bend) says it: it is wrong when it makes a frame at an address that is not in the list.

def Frames.only(+as: List<&2, Nat>) -> Ck.Rule:
  Ck.Rule{0n, Nil{}, Nil{}, Nil{}, Some{as}}

# the function f with the words ws has the code c
def Code.is(+x: Ss.Fix, +f: Nt.Fn, +ws: Bl.Words(), +c: Nt.Ins) -> Data:
  {Nt.Fun.code(Nt.Fun.find(Bl.Lane.fs(x), f), List.length(&2, Nt.Wd, ws)) == Some{c} : Maybe<&2, Nt.Ins>}

# from the function f to the function f1, by no step or by some functions that make no frame
def Without(+x: Ss.Fix, +p: Bl.Where, +n: Nat, +f: Nt.Fn, +ws: Bl.Words(), +h: Ss.Here, +j: Nat, +f1: Nt.Fn, +us: Bl.Words(), +k: Ss.Here) -> Data:
  Gc.Alt(Gc.And({n == j : Nat}, Gc.And({f == f1 : Nt.Fn}, Gc.And({ws == us : Bl.Words()}, {h == k : Ss.Here}))),
    Hp.Ex(Nt.Ins, c => Gc.And(Code.is(x, f, ws, c), Pc.Passes(Frames.only(Nil{}), n, c, ws, Bl.Lane.state(p, h), Bl.Lane.fs(x), Ps.Stop{j, f1, us, Bl.Lane.state(p, k)}))))

# as are the addresses of frames of d, each above the one before, as Bl.Forks.at. w: the word of the frames of d, in the memory m
def News(as: List<&2, Nat>, +d: Ss.Call, +m: Bl.Words(), +w: Nt.Wd, +k: Nat) -> Data:
  match as:
    case Nil{}:
      Unit
    case Con{+a, rest}:
      Hp.Ex(Fl.Frame, f => Hp.Ex(S.Frames(), fs => Gc.And(N.On(S.Call.frames(d), Con{f, fs}), Gc.And(Gc.Le(k, List.length(&2, Fl.Frame, fs)),
        Gc.And({Ck.Adr(N.Frame.down(Nat.sub(List.length(&2, Fl.Frame, S.Call.frames(d)), 1n+List.length(&2, Fl.Frame, fs)), m, w), 0n) == a : Nat}, News(rest, d, m, w, 1n+List.length(&2, Fl.Frame, fs)))))))

def Here.mem(k: Ss.Here) -> Bl.Words():
  match k:
    case Ss.Here{m, _, _, _, _}:
      m

# The run of o with the words ws, which comes to o2 with the words us in the memory k where the call d is, comes there from a function f1 at once. f1 makes frames of d alone, and what is before it makes none
def Next.call(+x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +n: Nat, +o: Ss.Go, +ws: Bl.Words(), +d: Ss.Call, +j: Nat, +o2: Ss.Go, +us: Bl.Words(), +k: Ss.Here) -> Data:
  Hp.Ex(Nt.Fn, f => Hp.Ex(Nt.Fn, f2 => Hp.Ex(Nat, j1 => Hp.Ex(Nt.Fn, f1 => Hp.Ex(Bl.Words(), vs => Hp.Ex(Ss.Here, h1 => Hp.Ex(Nt.Ins, c => Hp.Ex(List<&2, Nat>, as =>
    Gc.And(Gc.And({Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, {Ss.Go.fn(o2) == Some{f2} : Maybe<&2, Nt.Fn>}), Gc.And(Without(x, p, n, f, ws, h, j1, f1, vs, h1), Gc.And(Code.is(x, f1, vs, c),
      Gc.And({Hc.run(Frames.only(as), j1, c, vs, Bl.Lane.state(p, h1), Bl.Lane.fs(x)) == Ho.tail(j, f2, us, Bl.Lane.state(p, k)) : Nt.Res}, News(as, d, Here.mem(k), N.Call.word(d, us), 0n)))))))))))))

# the last function of a run that ends with r, as Ho.run says it
def Last.is(r: Nt.Res) -> Nt.Res:
  match r:
    case Nt.Res.ret{w, s}:
      Ho.done(w, s)
    case r0:
      r0

# the run ends with r before a next call: no function but the last one makes a frame
def Next.end(+x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +n: Nat, +o: Ss.Go, +ws: Bl.Words(), +r: Nt.Res) -> Data:
  Hp.Ex(Nt.Fn, f => Hp.Ex(Nat, j1 => Hp.Ex(Nt.Fn, f1 => Hp.Ex(Bl.Words(), vs => Hp.Ex(Ss.Here, h1 => Hp.Ex(Nt.Ins, c => Gc.And({Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, Gc.And(Without(x, p, n, f, ws, h, j1, f1, vs, h1),
    Gc.And(Code.is(x, f1, vs, c), {Ho.run(j1, c, vs, Bl.Lane.state(p, h1), Bl.Lane.fs(x)) == Last.is(r) : Nt.Res})))))))))

# No start of a function with a fork
# ----------------------------------

# after the act a the machine is at d, and pushed the forks hs so far
def Calm.at(a: Tr.Act, +g: N.Prog, +d: S.Cpu, +hs: N.Halfs()) -> Data:
  match a:
    case Tr.Act.turn{}:
      Gc.Alt({N.Enters(g, d) == False{} : Bool}, {hs == Nil{} : N.Halfs()})
    case Tr.Act.bulk{_, _}:
      Unit
    case Tr.Act.host{_}:
      Unit

def Is.more(all: Bool, as: Tr.Acts()) -> Bool:
  match all as:
    case False{} Nil{}:
      False{}
    case _ _:
      True{}

# After each turn of the way as from d and v on, a machine with a fork is at no start of a function. Without all, the last turn may come to one: there is the next call. hs: the forks from before
def Calm(as: Tr.Acts(), +all: Bool, +g: N.Prog, +d: S.Cpu, +v: Mm.Buffers, +hs: N.Halfs()) -> Data:
  match as:
    case Nil{}:
      Unit
    case Con{+a, +rest}:
      Hp.Ex(S.Cpu, d1 => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), gs => Gc.And(Tr.Step(a, N.Prog.two(g), d, v, d1, u, gs),
        Gc.And(Bool.pick(Data, Is.more(all, rest), Calm.at(a, g, d1, List.append(&2, N.Half, hs, gs)), Unit), Calm(rest, all, g, d1, u, List.append(&2, N.Half, hs, gs)))))))

# The law
# -------

# along the schedule as, or a longer one, the machine comes to the call d in the memory of k, in one step or more. next: d is the next call, so the forks of the way wait there, and the machine was at no start of a function with one of them
def Arrives(+next: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts(), +d: Ss.Call, +k: Ss.Here) -> Data:
  Hp.Ex(Tr.Acts(), bs => Hp.Ex(S.Cpu, z2 => Hp.Ex(Mm.Buffers, u => Hp.Ex(Bl.Words(), m => Hp.Ex(S.Space, s2 => Hp.Ex(Nt.Wd, w2 => Hp.Ex(N.Halfs(), hs => Gc.And(Along(as, bs), Gc.And(Gc.Le(1n, List.length(&2, Tr.Act, bs)), Gc.And(Tr.Track(bs, N.Prog.two(g), z, v, z2, u, hs),
    Gc.And(Gc.And(N.Prog.calls(g, l, d, w2, z2, u, S.Cells.with(cs, m), s2), Gc.And({k == Bl.Space.here(s2, m, Bl.Here.eng(k)) : Ss.Here}, Gc.And(Prog.has(g, x, u), Engine.is(l, u, Bl.Here.eng(k))))), Gc.And(Bool.pick(Data, next, Gc.And(Bl.Forks.at(hs, N.Prog.nums(g), d, m, w2, 0n), Calm(bs, False{}, g, z, v, Nil{})), Unit), N.Stay(N.Lane.others(l, N.Prog.layout(g), cs), m, S.Cells.mem(cs))))))))))))))

# or it comes to the end r of the run. No step at all when the code of c is only this return. next: there is no call before
def Ends(+next: Bool, +g: N.Prog, +l: Nat, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts(), +r: Nt.Res) -> Data:
  Hp.Ex(Tr.Acts(), bs => Hp.Ex(S.Cpu, z2 => Hp.Ex(Mm.Buffers, u => Hp.Ex(Bl.Words(), m => Hp.Ex(N.Halfs(), hs => Gc.And(Along(as, bs), Gc.And(Tr.Track(bs, N.Prog.two(g), z, v, z2, u, hs),
    Gc.And(Qt.Quits(N.Prog.nums(g), N.Prog.two(g), z2, u, r), Gc.And(Qt.Memory.is(g, m, u), Gc.And(Bool.pick(Data, next, Calm(bs, True{}, g, z, v, Nil{}), Unit), N.Stay(N.Lane.others(l, N.Prog.layout(g), cs), m, S.Cells.mem(cs))))))))))))

def Comes.all(+g: N.Prog, +x: Ss.Fix, +l: Nat, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Tr.Acts(), +oks: List<&2, Bool>) -> Type:
  @+d: Ss.Call -> @+j: Nat -> @+o2: Ss.Go -> @+vs: Bl.Words() -> @+k: Ss.Here -> @+i: Nat -> Gc.Lt(j, n) -> Bl.Calls.at(x, p, Bl.Space.here(s, S.Cells.mem(cs), Eng.with(e, oks)), zs, d, j, o2, vs, k, i, n, o, ws) ->
    Bl.Same.arrays(l, Bl.Space.here(s, S.Cells.mem(cs), e), k) -> Arrives(False{}, g, x, l, z, v, cs, as, d, k)

def Nexts.all(+g: N.Prog, +x: Ss.Fix, +l: Nat, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Tr.Acts(), +oks: List<&2, Bool>) -> Type:
  @+d: Ss.Call -> @+j: Nat -> @+o2: Ss.Go -> @+vs: Bl.Words() -> @+k: Ss.Here -> @+i: Nat -> Gc.Lt(j, n) -> Bl.Calls.at(x, p, Bl.Space.here(s, S.Cells.mem(cs), Eng.with(e, oks)), zs, d, j, o2, vs, k, i, n, o, ws) ->
    Next.call(x, p, Bl.Space.here(s, S.Cells.mem(cs), Eng.with(e, oks)), n, o, ws, d, j, o2, vs, k) -> Bl.Same.arrays(l, Bl.Space.here(s, S.Cells.mem(cs), e), k) -> Arrives(True{}, g, x, l, z, v, cs, as, d, k)

def Ends.all(+g: N.Prog, +x: Ss.Fix, +l: Nat, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Tr.Acts(), +oks: List<&2, Bool>) -> Type:
  @+r: Nt.Res -> {r == Ss.Go.run(n, o, ws, Bl.Lane.state(p, Bl.Space.here(s, S.Cells.mem(cs), Eng.with(e, oks))), Bl.Lane.fs(x)) : Nt.Res} -> Qt.Is.end(r, l) -> Qt.End.arrays(l, S.Cells.mem(cs), r) -> Ends(False{}, g, l, z, v, cs, as, r)

def Quits.all(+g: N.Prog, +x: Ss.Fix, +l: Nat, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Tr.Acts(), +oks: List<&2, Bool>) -> Type:
  @+r: Nt.Res -> {r == Ss.Go.run(n, o, ws, Bl.Lane.state(p, Bl.Space.here(s, S.Cells.mem(cs), Eng.with(e, oks))), Bl.Lane.fs(x)) : Nt.Res} -> Next.end(x, p, Bl.Space.here(s, S.Cells.mem(cs), Eng.with(e, oks)), n, o, ws, r) -> Qt.Is.end(r, l) -> Qt.End.arrays(l, S.Cells.mem(cs), r) -> Ends(True{}, g, l, z, v, cs, as, r)

# LAW, open: a lane made the steps as since its call c. Then Native has some answers oks with which its run is this one: for each call d that the run from c with n steps comes to, the machine comes to d on the way as, or on
# a way that goes on from it; and when the run ends with nothing, with no memory or in a trap, so for this end. At the next call, and at an end before it, the law says more (Nexts.all, Quits.all): what First.law of the state needs. The answers are the same for all four, since they decide which of them there is. zh, vh, hh: where the lane is now
def Turns.law() -> Type:
  @+g: N.Prog -> @+x: Ss.Fix -> @+l: Nat -> @+c: Ss.Call -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+cs: S.Cells -> @+s: S.Space -> @+p: Bl.Where -> @+e: Hp.Eng -> @+zs: Gc.Tree -> @+ws: Bl.Words() -> @+o: Ss.Go -> @+n: Nat ->
    @+as: Tr.Acts() -> @+zh: S.Cpu -> @+vh: Mm.Buffers -> @+hh: N.Halfs() -> Stands(g, x, l, c, z, v, cs, s, p, e, zs, ws, o) -> Tr.Track(as, N.Prog.two(g), z, v, zh, vh, hh) ->
      Sigma<&2, &1, List<&2, Bool>, oks => Comes.all(g, x, l, z, v, cs, s, p, e, zs, ws, o, n, as, oks) & (Nexts.all(g, x, l, z, v, cs, s, p, e, zs, ws, o, n, as, oks) & (Ends.all(g, x, l, z, v, cs, s, p, e, ws, o, n, as, oks) & Quits.all(g, x, l, z, v, cs, s, p, e, ws, o, n, as, oks)))>
