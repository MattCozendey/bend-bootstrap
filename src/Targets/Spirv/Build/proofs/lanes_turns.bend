import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/lane_collect.bend as Lc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../../../Shared/proofs/u32_group.bend as Gr
import ./lanes_block.bend as Bl
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_program.bend as Pr
import ./lanes_quits.bend as Qt
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/run.bend as R
import ./lanes_track.bend as Tr
import ./lanes_says.bend as Sy
import ./lanes_follow.bend as Fo
import ../../../../Compiler/Select/impl.bend as Sl
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/impl.bend as Sh
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/proofs/passes.bend as Ps
import ../../../../Compiler/Native/proofs/hop.bend as Ho
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/checked_passes.bend as Pc
import ../../../../Compiler/Native/proofs/checked_hop.bend as Hc
import ../../Link/proofs/state.bend as St
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/cells.bend as Ce
import ../../Link/proofs/layout.bend as Ly
import ../../Machine/proofs/group.bend as Sc
import ../../Machine/proofs/writes.bend as W
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/num.bend as Nm

# The way of a lane to its next call
# ==================================
#
# This is the text of Turns.law on which a lane is built, in place of the one in ./lanes_block.bend and of Quits.law in ./lanes_quits.bend. What those did not say:
# - the walk goes by a schedule: what the machine does at each step, and what the host puts. A lane has made some steps since its call, and the law speaks of the way that goes on from there, not of some way with other answers;
# - the answers oks of the engine in Native come from the schedule, and are the same for all calls d that the run comes to;
# - the buffer 3 has the program;
# - the host puts what a host puts (Hosted): a number of pages that no host gives is no answer that the model of it gives;
# - the engine e has as many pages as the program of the first lane counts. With more in e, Native makes a cell where the machine asks the host, who may refuse. What is asked here of c is there at d again;
# - the forks that the lane pushed wait at d only when d is the NEXT call. A run comes to more calls than one: when c pushes a fork and the next call returns at once, the frame of this fork is gone at the call after it. So Nexts.all says it, for a run with
#   no new frame before the last function on the way (Next.call, about Native alone). There a lane with a fork is at no start of a function before d either;
# - what each step of the way touches. For a rule q of the memory that the run of Native keeps, each turn touches only words that q allows, and places that q lets nobody write are the same all the way (Says).
# The way is Track of ./lanes_track.bend: the acts say all that a turn does not fix, so the same acts come to the same place.

# The premises
# ------------

# the engine e of Native fits to the slice v: its pages are those that the program counts (the word 32 of control; what the host gave is in the word 34, and may be more), and it stops where the host does, at the most pages
# of all. A lane other than the first one has only its piece (Far.eng of ./lanes_block.bend), and there Lane.tight says it: what it may read are the pages of the whole memory
def Engine.is(l: Nat, p: Bl.Where, +v: Mm.Buffers, +e: Hp.Eng) -> Data:
  match l p:
    case 0n _:
      Gc.And(St.Counts(True{}, v, 1, Nu.n16(), Hp.Eng.pages(e)), {Hp.Eng.max(e) == N.Pages.most() : Nat})
    case 1n+_ Bl.Where{_, _, _, _, _, Some{+n}}:
      Hp.Ex(U32, q => Gc.And(Fo.Pages(v, 1, q), Gc.Le(n, U32.to_nat(q))))
    case 1n+_ Bl.Where{_, _, _, _, _, None{}}:
      Empty

# The buffers of the lane: control is one slice, the program says how wide its frames are, and in those of the first lane the memory and the arrays have no more pages than a host gives, and the words of the arrays that nobody uses are 0
def Arrays.fit(l: Nat, +v: Mm.Buffers, +m: Bl.Words()) -> Data:
  match l:
    case 0n:
      Gc.And(Ce.FlatZero(v, Nv.Wds.length(Nt.Flat.ws(Nt.Mem.get(m, Nt.Flat.at())))), Gc.And(Hp.Ex(U32, q => Gc.And(Fo.Pages(v, 1, q), Gc.Le(U32.to_nat(q), N.Pages.most()))), Hp.Ex(U32, q => Gc.And(Fo.Pages(v, 2, q), Gc.Le(U32.to_nat(q), N.Pages.most())))))
    case 1n+_:
      Unit

# the registers behind those of Native (the words 16 to 31 of control) are the words us with which Native runs. Of a blank one nothing is known, and the first four are blank
def Regs.fit(p: Bl.Where, +n: Lr.Nums, +v: Mm.Buffers) -> Data:
  match p:
    case Bl.Where{_, +us, _, _, _, _}:
      Gc.And(St.Words(us, n, v, 0, 16n), Gc.And(St.Blanks(4n, us), Gc.Le(List.length(&2, Nt.Wd, us), 16n)))

def Buffers.fit(+l: Nat, +two: Nat, +v: Mm.Buffers, +m: Bl.Words()) -> Data:
  Gc.And(Gc.And({W.Size(v, 0) == Some{Gr.U(Sc.Slice.size(two))} : Maybe<&2, U32>}, {Nm.fits(Nu.n30(), Sc.Slice.size(two)) == True{} : Bool}), Gc.And({Me.Read(v, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, Arrays.fit(l, v, m)))

def Fits(+l: Nat, +g: N.Prog, +p: Bl.Where, +v: Mm.Buffers, +m: Bl.Words()) -> Data:
  Gc.And(Regs.fit(p, N.Prog.nums(g), v), Buffers.fit(l, N.Prog.two(g), v, m))

def Eng.with(e: Hp.Eng, +oks: List<&2, Bool>) -> Hp.Eng:
  match e:
    case Hp.Eng{p, m, _}:
      Hp.Eng{p, m, oks}

def Prog.has(g: N.Prog, +x: Ss.Fix, +v: Mm.Buffers) -> Data:
  match g:
    case N.Prog{+bs, +n, +y, +top, +two, +ms}:
      Pr.Loaded(x, bs, n, y, top, two, ms, v)

# the words us are in the frame of the machine z
def Words.at(g: N.Prog, z: S.Cpu, +v: Mm.Buffers, +us: Bl.Words()) -> Data:
  match g z:
    case N.Prog{_, +n, _, +top, _, _} S.Cpu{_, +fp, +alt, _, _}:
      Hp.Ex(Bool, bank => Gc.And(Gc.And({fp == Gr.U(Fr.Fp(1n, top, bank)) : U32}, {alt == Gr.U(Fr.Alt(1n, top, bank)) : U32}), St.Words(us, n, v, 0, Fr.Fp(1n, top, bank))))

# s2 has the places of s: only its registers and its cells are of now
def Space.like(s: S.Space, s2: S.Space) -> Data:
  match s s2:
    case S.Space{+start, +lim, +base, +old, _, _} S.Space{+start2, +lim2, +base2, +old2, _, _}:
      Gc.And({start2 == start : Nat}, Gc.And({lim2 == lim : Nat}, Gc.And({base2 == base : Nat}, {old2 == old : Nat})))

# WHICH FIX: for the first lane Engine.is says that the most pages of e are N.Pages.most(), and Lane.tight that they are those of x. So x is a Fix with 65536 pages; with the pages of a driver in x there is no such state, and the law says
# nothing. ./lanes_turns_real.bend has these premises on a state that is written down.
# The lane l stands at the call c, in the function o with the words ws, which are those in the frame: the first word of its code comes next, on the machine z with the slice v. e: the engine of Native, but for its answers
def Stands(+g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go) -> Data:
  Hp.Ex(Nt.Wd, w => Gc.And({N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}, Gc.And(Gc.And(N.Prog.calls(g, l, c, w, z, v, cs, s), Words.at(g, z, v, ws)), Gc.And(Bl.Where.is(l, N.Prog.layout(g), cs, s, p), Gc.And(Bl.Lane.tight(x, p, Bl.Space.here(s, S.Cells.mem(cs), e), zs),
    Gc.And(Bl.Lane.all(p, Bl.Space.here(s, S.Cells.mem(cs), e), Ss.Call.trees(c), ws), Gc.And(Gc.And({Ss.Go.fn(o) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>}, {Ss.Go.suits(o, c) == True{} : Bool}), Gc.And(Prog.has(g, x, v), Gc.And(Engine.is(l, p, v, e), Fits(l, g, p, v, S.Cells.mem(cs)))))))))))

# c is no function with a mark, and no scan is open: as Fresh of ./lanes_ways.bend, for the function of a call
def Fresh(+g: N.Prog, +c: Ss.Call, +v: Mm.Buffers) -> Data:
  Gc.And({Ly.Fn.is_bulk(Ss.Call.fn(c)) == False{} : Bool}, N.Scan.none(v, N.Prog.two(g)))

# The next call, in Native
# ------------------------
#
# A code makes its frames in the last function before the next call: a function that starts again after a collection, and Rt.eval, Rt.apply and Rt.call when they go over into one another, make none. The run that keeps a rule
# (../../../../Compiler/Native/proofs/checked.bend) says it: it is wrong when it makes a frame at an address that is not in the list.

def Frames.only(+as: List<&2, Nat>) -> Ck.Rule:
  Ck.Rule{0n, Nil{}, Nil{}, Nil{}, Some{as}, False{}}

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

# The code c ends the run with r: at once, or it goes on with Rt.output, which does (a block that finds that a word does not hold its number: it may have made a frame before). Rt.output is no start of N.Enters
def Quits.with(+x: Ss.Fix, +p: Bl.Where, +j: Nat, +c: Nt.Ins, +vs: Bl.Words(), +h: Ss.Here, +r: Nt.Res) -> Data:
  Gc.Alt({Ho.run(j, c, vs, Bl.Lane.state(p, h), Bl.Lane.fs(x)) == Last.is(r) : Nt.Res}, Hp.Ex(Nat, i => Hp.Ex(Bl.Words(), us => Hp.Ex(Ss.Here, k => Hp.Ex(Nt.Ins, d =>
    Gc.And({Ho.run(j, c, vs, Bl.Lane.state(p, h), Bl.Lane.fs(x)) == Ho.tail(i, Nt.Fn.rt{Sl.Rt.output()}, us, Bl.Lane.state(p, k)) : Nt.Res}, Gc.And(Code.is(x, Nt.Fn.rt{Sl.Rt.output()}, us, d), {Ho.run(i, d, us, Bl.Lane.state(p, k), Bl.Lane.fs(x)) == Last.is(r) : Nt.Res})))))))

# the run ends with r before a next call: no function before the one that ends it makes a frame
def Next.end(+x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +n: Nat, +o: Ss.Go, +ws: Bl.Words(), +r: Nt.Res) -> Data:
  Hp.Ex(Nt.Fn, f => Hp.Ex(Nat, j1 => Hp.Ex(Nt.Fn, f1 => Hp.Ex(Bl.Words(), vs => Hp.Ex(Ss.Here, h1 => Hp.Ex(Nt.Ins, c => Gc.And({Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, Gc.And(Without(x, p, n, f, ws, h, j1, f1, vs, h1),
    Gc.And(Code.is(x, f1, vs, c), Quits.with(x, p, j1, c, vs, h1, r))))))))))

# The run that keeps a rule of the memory
# ---------------------------------------

# as Bl.Goes.on, and each word that the run loads or stores on the way is one that q allows
def Goes.kept(+q: Ck.Rule, +x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +n: Nat, +o: Ss.Go, +ws: Bl.Words(), +j: Nat, +o2: Ss.Go, +us: Bl.Words(), +k: Ss.Here) -> Data:
  Hp.Ex(Nt.Fn, f => Hp.Ex(Nt.Ins, c => Hp.Ex(Nt.Fn, f2 => Gc.And(Gc.And({Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, {Ss.Go.fn(o2) == Some{f2} : Maybe<&2, Nt.Fn>}), Gc.And(Code.is(x, f, ws, c),
    Pc.Passes(q, n, c, ws, Bl.Lane.state(p, h), Bl.Lane.fs(x), Ps.Stop{j, f2, us, Bl.Lane.state(p, k)}))))))

# the same for a run that ends with r
def Ends.kept(+q: Ck.Rule, +x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +n: Nat, +o: Ss.Go, +ws: Bl.Words(), +r: Nt.Res) -> Data:
  Hp.Ex(Nt.Fn, f => Hp.Ex(Nt.Ins, c => Gc.And({Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, Gc.And(Code.is(x, f, ws, c), {Ck.Ins.run(q, n, c, ws, Bl.Lane.state(p, h), Bl.Lane.fs(x)) == r : Nt.Res}))))

# To the nearest call
# -------------------

def Fns.has(fs: List<&2, Nt.Fn>, +f: Nt.Fn) -> Bool:
  match fs:
    case Nil{}:
      False{}
    case Con{g, rest}:
      Nt.Fn.is_eq(g, f) || Fns.has(rest, f)

# where the way in Native ends: in the function f with the words ws and j steps left, or with the result r
def Goal.is(+e: Nt.Res, +n: Nat, +c: Nt.Ins, +ws: Bl.Words(), +s: Nt.State, +x: Ss.Fix) -> Data:
  {Ho.run(n, c, ws, s, Bl.Lane.fs(x)) == e : Nt.Res}

# The function f with the words ws goes on with others, m of them, and then comes to e at once. None of these is one that a call of Flow goes to (N.Fns), or it comes right behind the function that collects: that one goes back
# to the function that asked for room. Next.call and Next.end allow more: Rt.eval, Rt.apply and Rt.call go over into another call with no frame, and a run through such a call comes to a later one
def Alone.run(m: Nat, +fns: List<&2, Nt.Fn>, +x: Ss.Fix, +n: Nat, +f: Nt.Fn, +ws: Bl.Words(), +s: Nt.State, +e: Nt.Res) -> Data:
  match m:
    case 0n:
      Hp.Ex(Nt.Ins, c => Gc.And(Code.is(x, f, ws, c), Goal.is(e, n, c, ws, s, x)))
    case 1n+m0:
      Hp.Ex(Nt.Ins, c => Hp.Ex(Nat, j => Hp.Ex(Nt.Fn, g => Hp.Ex(Bl.Words(), us => Hp.Ex(Nt.State, t => Gc.And(Code.is(x, f, ws, c), Gc.And(Goal.is(Ho.tail(j, g, us, t), n, c, ws, s, x),
        Gc.And(Gc.Alt({Fns.has(fns, g) == False{} : Bool}, {f == Nt.Fn.rt{Sl.Rt.collect(Nat.sub(List.length(&2, Nt.Wd, ws), 2n))} : Nt.Fn}), Alone.run(m0, fns, x, j, g, us, t, e)))))))))

# the run of o with the words ws comes to d in o2 as its NEAREST call
def Near.call(+x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +n: Nat, +o: Ss.Go, +ws: Bl.Words(), +j: Nat, +o2: Ss.Go, +us: Bl.Words(), +k: Ss.Here) -> Data:
  Hp.Ex(Nat, m => Hp.Ex(Nt.Fn, f => Hp.Ex(Nt.Fn, f2 => Gc.And(Gc.And({Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, {Ss.Go.fn(o2) == Some{f2} : Maybe<&2, Nt.Fn>}),
    Alone.run(m, N.Fns(Ss.Fix.bs(x)), x, n, f, ws, Bl.Lane.state(p, h), Ho.tail(j, f2, us, Bl.Lane.state(p, k)))))))

# the run of o with the words ws ends with r, and comes to no call before
def Near.end(+x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +n: Nat, +o: Ss.Go, +ws: Bl.Words(), +r: Nt.Res) -> Data:
  Hp.Ex(Nat, m => Hp.Ex(Nt.Fn, f => Gc.And({Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, Alone.run(m, N.Fns(Ss.Fix.bs(x)), x, n, f, ws, Bl.Lane.state(p, h), Last.is(r)))))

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

# The machine is in its call
# --------------------------

# ALONE: the machine d1 behind a turn from d is at no start of a function of the program, or the turn came back from a collection
def Alone(+g: N.Prog, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu) -> Data:
  Gc.Alt({N.Enters(g, d1) == False{} : Bool}, Tr.Backs(True{}, N.Prog.two(g), d, v))

# the call gives a value to a frame that waits
def Gives(c: Ss.Call) -> Bool:
  match c:
    case Ss.Call.block{_, Fl.Way.frame{}, Fl.Val.con{_, _}, _}:
      True{}
    case _:
      False{}

# behind the last turn of the way. At the next call e it is in the call, and when e gives a value to a frame the turn was a jump that is sure (SURE). With no e it is an end: no start of a function was there
def Clear.last(e: Maybe<&2, Ss.Call>, +g: N.Prog, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu) -> Data:
  match e:
    case Some{+c}:
      Gc.And(N.Above(d1), Gc.Alt({Gives(c) == False{} : Bool}, Tr.Jumps(True{}, N.Prog.two(g), d, v)))
    case None{}:
      Alone(g, d, v, d1)

def Clear.at(a: Tr.Act, rest: Tr.Acts(), +e: Maybe<&2, Ss.Call>, +g: N.Prog, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu) -> Data:
  match a rest:
    case Tr.Act.turn{} Nil{}:
      Clear.last(e, g, d, v, d1)
    case Tr.Act.turn{} Con{_, _}:
      Gc.And(Alone(g, d, v, d1), N.Above(d1))
    case _ _:
      Unit

# what each turn of the way as from d and v on leaves behind it. Between a call and the nearest next one the run of Native comes to no function of the program but its own, and to its own only by a collection (Near.call)
def Clear(as: Tr.Acts(), +e: Maybe<&2, Ss.Call>, +g: N.Prog, +d: S.Cpu, +v: Mm.Buffers) -> Data:
  match as:
    case Nil{}:
      Unit
    case Con{+a, +rest}:
      Hp.Ex(S.Cpu, d1 => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), gs => Gc.And(Tr.Step(a, N.Prog.two(g), d, v, d1, u, gs), Gc.And(Clear.at(a, rest, e, g, d, v, d1), Clear(rest, e, g, d1, u))))))

# A helper that gives up
# ----------------------

# the machine z is before an instruction at which a helper gives up
def Gives.up(+two: Nat, +z: S.Cpu, +u: Mm.Buffers) -> Data:
  Hp.Ex(List<&2, U32>, xs => Hp.Ex(U32, y => Gc.And(Gt.Runs(Ks.Turn.head(), 0, 0, S.Cpu.vars(z, Gr.U(two)), u, xs, u), Gc.And(R.Is(N.Gives.out(), xs, u, y), {U32.is_ne(y, 0) == True{} : Bool}))))

# where the machine is at an end: the end r of the run, or a helper gives up
def Stops(+n: Lr.Nums, +two: Nat, +z: S.Cpu, +u: Mm.Buffers, r: Maybe<&2, Nt.Res>) -> Data:
  match r:
    case Some{+r0}:
      Qt.Quits(n, two, z, u, r0)
    case None{}:
      Gives.up(two, z, u)

# Collections on the way
# ----------------------

# the turn was a return from a collection, as the case First of Before in ../../Machine/group.bend
def Back() -> Sh.Exp:
  Ma.And(G.Op.is(Ma.Op.goto_one{}), Ma.Eq(Ma.XH(), Ma.K(1920)))

# one turn. y: whether it was such a return
def Turn.back(+two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +y: U32) -> Data:
  Hp.Ex(List<&2, U32>, vs => Hp.Ex(List<&2, U32>, ws => Gc.And(Tr.From(two, vs, d), Gc.And(N.Turned(two, vs, v, ws, u), Gc.And(S.Vars.cpu(ws, d1), {Me.Exp.eval(Back(), 0, ws, u) == Some{y} : Maybe<&2, U32>})))))

def Never.at(a: Tr.Act, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers) -> Data:
  match a:
    case Tr.Act.turn{}:
      Turn.back(two, d, v, d1, u, 0)
    case _:
      Unit

# no turn of the way is a return from a collection
def Never(as: Tr.Acts(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers) -> Data:
  match as:
    case Nil{}:
      Unit
    case Con{+a, rest}:
      Hp.Ex(S.Cpu, d1 => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), gs => Gc.And(Tr.Step(a, two, d, v, d1, u, gs), Gc.And(Never.at(a, two, d, v, d1, u), Never(rest, two, d1, u))))))

# the last return from a collection on the way bs. Behind it the lane stands at its call c again, with the words us, in the memory and the space after the collection, and the trees zs are those of the watched frames that the
# collection kept. It pushed no fork before. The notes and what is shown are those of cs
def Again(+g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +zs: Gc.Tree, +o: Ss.Go, +bs: Tr.Acts()) -> Data:
  Hp.Ex(Tr.Acts(), b1 => Hp.Ex(Tr.Acts(), b2 => Hp.Ex(S.Cpu, d0 => Hp.Ex(Mm.Buffers, v0 => Hp.Ex(S.Cpu, z1 => Hp.Ex(Mm.Buffers, v1 => Hp.Ex(Bl.Words(), m => Hp.Ex(S.Space, s1 => Hp.Ex(Hp.Eng, e => Hp.Ex(Bl.Words(), us =>
    Gc.And({bs == List.append(&2, Tr.Act, b1, Con{Tr.Act.turn{}, b2}) : Tr.Acts()}, Gc.And(Gc.And(Tr.Track(b1, N.Prog.two(g), z, v, d0, v0, Nil{}), Gc.And(Tr.Step(Tr.Act.turn{}, N.Prog.two(g), d0, v0, z1, v1, Nil{}), Turn.back(N.Prog.two(g), d0, v0, z1, v1, 1))),
      Gc.And(Gc.And(Stands(g, x, l, c, z1, v1, S.Cells.with(cs, m), s1, p, e, zs, us, o), Fresh(g, c, v1)), Gc.And(Gc.And(Space.like(s, s1), Sy.Watch.holds(zs, m, S.Space.lay(s1), Sy.Cells.shown(cs), S.Space.watch(s1, 0n))),
        Gc.And(N.Stay(N.Lane.others(l, N.Prog.layout(g), cs), m, S.Cells.mem(cs)), Never(b2, N.Prog.two(g), z1, v1))))))))))))))))

# either no collection was on the way, and the lane has all its watched frames, or it stood at c again with the first i of them
def Whole(+g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +zs: Gc.Tree, +i: Nat, +o: Ss.Go, +bs: Tr.Acts()) -> Data:
  Gc.Alt(Gc.And(Gc.Le(Gc.Tree.count(zs), i), Never(bs, N.Prog.two(g), z, v)), Again(g, x, l, c, z, v, cs, s, p, Lc.take(i, zs), o, bs))

def Hosts(as: Tr.Acts()) -> Data:
  match as:
    case Nil{}:
      Unit
    case Con{Tr.Act.host{_}, rest}:
      Hosts(rest)
    case Con{Tr.Act.turn{}, _}:
      Empty
    case Con{Tr.Act.bulk{_, _}, _}:
      Empty

# No turn of the lane goes on from the place bs where a helper gives up (r is None): the schedule as that it made (Poor of ./lanes_says.bend) ends before it, or there, but for what the host puts
def Behind(r: Maybe<&2, Nt.Res>, +as: Tr.Acts(), +bs: Tr.Acts()) -> Data:
  match r:
    case Some{_}:
      Unit
    case None{}:
      Hp.Ex(Tr.Acts(), q => Gc.Alt({bs == List.append(&2, Tr.Act, as, q) : Tr.Acts()}, Gc.And({as == List.append(&2, Tr.Act, bs, q) : Tr.Acts()}, Hosts(q))))

# The law
# -------

# along the schedule as, or a longer one, the machine comes to the call d in the memory of k, in one step or more, the last one a turn with no mark, and there no scan is open. The watched words hold the first i of the trees zs in the shown cells, as at c: those that the lane still has. next: d is the next call, so the forks of the way wait there, above the frames that c leaves, a collection on the way is known (Whole), and Says holds on the way
def Arrives(+next: Bool, +near: Bool, +q: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +zs: Gc.Tree, +i: Nat, +c: Ss.Call, +o: Ss.Go, +as: Tr.Acts(), +d: Ss.Call, +vs: Bl.Words(), +k: Ss.Here) -> Data:
  Hp.Ex(Tr.Acts(), bs => Hp.Ex(S.Cpu, z2 => Hp.Ex(Mm.Buffers, u => Hp.Ex(Bl.Words(), m => Hp.Ex(S.Space, s2 => Hp.Ex(Nt.Wd, w2 => Hp.Ex(N.Halfs(), hs => Gc.And(Sy.Along(as, bs), Gc.And(Gc.And(Gc.Le(1n, List.length(&2, Tr.Act, bs)), Gc.And({Tr.Ends.turn(bs) == True{} : Bool}, Fresh(g, d, u))), Gc.And(Tr.Track(bs, N.Prog.two(g), z, v, z2, u, hs),
    Gc.And(Gc.And(Gc.And(N.Prog.calls(g, l, d, w2, z2, u, S.Cells.with(cs, m), s2), Gc.And(Gc.And(Words.at(g, z2, u, vs), {w2 == N.Call.word(d, vs) : Nt.Wd}), Space.like(s, s2))), Gc.And(Gc.And({k == Bl.Space.here(s2, m, Bl.Here.eng(k)) : Ss.Here}, Sy.Watch.holds(Lc.take(i, zs), m, S.Space.lay(s2), Sy.Cells.shown(cs), S.Space.watch(s2, 0n))), Gc.And(Prog.has(g, x, u), Gc.And(Engine.is(l, p, u, Bl.Here.eng(k)), Fits(l, g, p, u, m))))), Gc.And(Bool.pick(Data, next, Gc.And(Gc.And(Bl.Forks.at(hs, N.Prog.nums(g), d, m, w2, Bl.Len(Bl.Call.below(c))), Whole(g, x, l, c, z, v, cs, s, p, zs, i, o, bs)), Gc.And(Gc.And(Calm(bs, False{}, g, z, v, Nil{}), Bool.pick(Data, near, Clear(bs, Some{d}, g, z, v), Unit)), Sy.Says(bs, List.length(&2, Tr.Act, as), False{}, q, ps, N.Prog.two(g), z, v))), Unit), N.Stay(N.Lane.others(l, N.Prog.layout(g), cs), m, S.Cells.mem(cs))))))))))))))

# near: no call was on the way at all. Or it comes to the end r of the run, or with no r to the place where a helper gives up. No step at all when the code of c is only this return. next: there is no call before
def Ends(+next: Bool, +near: Bool, +q: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +zs: Gc.Tree, +o: Ss.Go, +as: Tr.Acts(), +r: Maybe<&2, Nt.Res>) -> Data:
  Hp.Ex(Tr.Acts(), bs => Hp.Ex(S.Cpu, z2 => Hp.Ex(Mm.Buffers, u => Hp.Ex(Bl.Words(), m => Hp.Ex(N.Halfs(), hs => Gc.And(Gc.And(Sy.Along(as, bs), Behind(r, as, bs)), Gc.And(Tr.Track(bs, N.Prog.two(g), z, v, z2, u, hs),
    Gc.And(Stops(N.Prog.nums(g), N.Prog.two(g), z2, u, r), Gc.And(Gc.And(Qt.Memory.is(g, m, u), N.Scan.none(u, N.Prog.two(g))), Gc.And(Bool.pick(Data, next, Gc.And(Gc.And(Gc.And(Calm(bs, True{}, g, z, v, Nil{}), Bool.pick(Data, near, Clear(bs, None{}, g, z, v), Unit)), Hp.Ex(Nat, i => Whole(g, x, l, c, z, v, cs, s, p, zs, i, o, bs))), Sy.Says(bs, List.length(&2, Tr.Act, as), False{}, q, ps, N.Prog.two(g), z, v)), Unit), N.Stay(N.Lane.others(l, N.Prog.layout(g), cs), m, S.Cells.mem(cs))))))))))))

def Comes.all(+g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Tr.Acts(), +oks: List<&2, Bool>) -> Type:
  @+d: Ss.Call -> @+j: Nat -> @+o2: Ss.Go -> @+vs: Bl.Words() -> @+k: Ss.Here -> @+i: Nat -> Gc.Lt(j, n) -> Bl.Calls.at(x, p, Bl.Space.here(s, S.Cells.mem(cs), Eng.with(e, oks)), zs, d, j, o2, vs, k, i, n, o, ws) ->
    Bl.Same.arrays(l, Bl.Space.here(s, S.Cells.mem(cs), e), k) -> Arrives(False{}, False{}, Ck.Rule.all(), Nil{}, g, x, l, z, v, cs, s, p, zs, i, c, o, as, d, vs, k)

def Nexts.all(+g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Tr.Acts(), +oks: List<&2, Bool>) -> Type:
  @+q: Ck.Rule -> @+ps: Bl.Spots() -> @+d: Ss.Call -> @+j: Nat -> @+o2: Ss.Go -> @+vs: Bl.Words() -> @+k: Ss.Here -> @+i: Nat -> Gc.Lt(j, n) -> Bl.Calls.at(x, p, Bl.Space.here(s, S.Cells.mem(cs), Eng.with(e, oks)), zs, d, j, o2, vs, k, i, n, o, ws) ->
    Next.call(x, p, Bl.Space.here(s, S.Cells.mem(cs), Eng.with(e, oks)), n, o, ws, d, j, o2, vs, k) ->
    Goes.kept(q, x, p, Bl.Space.here(s, S.Cells.mem(cs), Eng.with(e, oks)), n, o, ws, j, o2, vs, k) -> {Sy.Shut(ps, q) == True{} : Bool} -> Bl.Same.arrays(l, Bl.Space.here(s, S.Cells.mem(cs), e), k) -> Arrives(True{}, False{}, q, ps, g, x, l, z, v, cs, s, p, zs, i, c, o, as, d, vs, k)

# the same, and the way is Clear: for the nearest one alone
def Nexts.near(+g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Tr.Acts(), +oks: List<&2, Bool>) -> Type:
  @+q: Ck.Rule -> @+ps: Bl.Spots() -> @+d: Ss.Call -> @+j: Nat -> @+o2: Ss.Go -> @+vs: Bl.Words() -> @+k: Ss.Here -> @+i: Nat -> Gc.Lt(j, n) -> Bl.Calls.at(x, p, Bl.Space.here(s, S.Cells.mem(cs), Eng.with(e, oks)), zs, d, j, o2, vs, k, i, n, o, ws) ->
    Next.call(x, p, Bl.Space.here(s, S.Cells.mem(cs), Eng.with(e, oks)), n, o, ws, d, j, o2, vs, k) -> Near.call(x, p, Bl.Space.here(s, S.Cells.mem(cs), Eng.with(e, oks)), n, o, ws, j, o2, vs, k) ->
    Goes.kept(q, x, p, Bl.Space.here(s, S.Cells.mem(cs), Eng.with(e, oks)), n, o, ws, j, o2, vs, k) -> {Sy.Shut(ps, q) == True{} : Bool} -> Bl.Same.arrays(l, Bl.Space.here(s, S.Cells.mem(cs), e), k) -> Arrives(True{}, True{}, q, ps, g, x, l, z, v, cs, s, p, zs, i, c, o, as, d, vs, k)

def Ends.all(+g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Tr.Acts(), +oks: List<&2, Bool>) -> Type:
  @+r: Nt.Res -> {r == Ss.Go.run(n, o, ws, Bl.Lane.state(p, Bl.Space.here(s, S.Cells.mem(cs), Eng.with(e, oks))), Bl.Lane.fs(x)) : Nt.Res} -> Qt.Is.end(r, l) -> Qt.End.arrays(l, S.Cells.mem(cs), r) -> Ends(False{}, False{}, Ck.Rule.all(), Nil{}, g, x, l, c, z, v, cs, s, p, zs, o, as, Some{r})

def Quits.all(+g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Tr.Acts(), +oks: List<&2, Bool>) -> Type:
  @+q: Ck.Rule -> @+ps: Bl.Spots() -> @+r: Nt.Res -> {r == Ss.Go.run(n, o, ws, Bl.Lane.state(p, Bl.Space.here(s, S.Cells.mem(cs), Eng.with(e, oks))), Bl.Lane.fs(x)) : Nt.Res} -> Next.end(x, p, Bl.Space.here(s, S.Cells.mem(cs), Eng.with(e, oks)), n, o, ws, r) ->
    Ends.kept(q, x, p, Bl.Space.here(s, S.Cells.mem(cs), Eng.with(e, oks)), n, o, ws, r) -> {Sy.Shut(ps, q) == True{} : Bool} -> Qt.Is.end(r, l) -> Qt.End.arrays(l, S.Cells.mem(cs), r) -> Ends(True{}, False{}, q, ps, g, x, l, c, z, v, cs, s, p, zs, o, as, Some{r})

# the same, and the way is Clear: for the nearest one alone
def Quits.near(+g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Tr.Acts(), +oks: List<&2, Bool>) -> Type:
  @+q: Ck.Rule -> @+ps: Bl.Spots() -> @+r: Nt.Res -> {r == Ss.Go.run(n, o, ws, Bl.Lane.state(p, Bl.Space.here(s, S.Cells.mem(cs), Eng.with(e, oks))), Bl.Lane.fs(x)) : Nt.Res} -> Next.end(x, p, Bl.Space.here(s, S.Cells.mem(cs), Eng.with(e, oks)), n, o, ws, r) ->
    Near.end(x, p, Bl.Space.here(s, S.Cells.mem(cs), Eng.with(e, oks)), n, o, ws, r) -> Ends.kept(q, x, p, Bl.Space.here(s, S.Cells.mem(cs), Eng.with(e, oks)), n, o, ws, r) -> {Sy.Shut(ps, q) == True{} : Bool} -> Qt.Is.end(r, l) -> Qt.End.arrays(l, S.Cells.mem(cs), r) -> Ends(True{}, True{}, q, ps, g, x, l, c, z, v, cs, s, p, zs, o, as, Some{r})

# the run has made an array at its end r
def Made(+m: Bl.Words(), r: Nt.Res) -> Type:
  match r:
    case Nt.Res.ret{_, Nt.State{+k, _, _, _, _}}:
      {Nt.Mem.get(k, Nt.Flat.at()) == Nt.Mem.get(m, Nt.Flat.at()) : Nt.Wd} -> Empty
    case _:
      Empty

# A HELPER that comes neither to the next call nor to an end of Quits.all: the nearest call d, or the end r, has an array that the run made. Then the machine comes to where a helper gives up
def Helper.calls(+g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Tr.Acts(), +oks: List<&2, Bool>) -> Type:
  @+q: Ck.Rule -> @+ps: Bl.Spots() -> @+d: Ss.Call -> @+j: Nat -> @+o2: Ss.Go -> @+vs: Bl.Words() -> @+k: Ss.Here -> @+i: Nat -> Gc.Lt(0n, l) -> Gc.Lt(j, n) -> Bl.Calls.at(x, p, Bl.Space.here(s, S.Cells.mem(cs), Eng.with(e, oks)), zs, d, j, o2, vs, k, i, n, o, ws) ->
    Next.call(x, p, Bl.Space.here(s, S.Cells.mem(cs), Eng.with(e, oks)), n, o, ws, d, j, o2, vs, k) -> Near.call(x, p, Bl.Space.here(s, S.Cells.mem(cs), Eng.with(e, oks)), n, o, ws, j, o2, vs, k) ->
    Goes.kept(q, x, p, Bl.Space.here(s, S.Cells.mem(cs), Eng.with(e, oks)), n, o, ws, j, o2, vs, k) -> {Sy.Shut(ps, q) == True{} : Bool} -> (Bl.Same.arrays(l, Bl.Space.here(s, S.Cells.mem(cs), e), k) -> Empty) -> Ends(True{}, True{}, q, ps, g, x, l, c, z, v, cs, s, p, zs, o, as, None{})

def Helper.ends(+g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Tr.Acts(), +oks: List<&2, Bool>) -> Type:
  @+q: Ck.Rule -> @+ps: Bl.Spots() -> @+r: Nt.Res -> Gc.Lt(0n, l) -> {r == Ss.Go.run(n, o, ws, Bl.Lane.state(p, Bl.Space.here(s, S.Cells.mem(cs), Eng.with(e, oks))), Bl.Lane.fs(x)) : Nt.Res} -> Next.end(x, p, Bl.Space.here(s, S.Cells.mem(cs), Eng.with(e, oks)), n, o, ws, r) ->
    Near.end(x, p, Bl.Space.here(s, S.Cells.mem(cs), Eng.with(e, oks)), n, o, ws, r) -> Ends.kept(q, x, p, Bl.Space.here(s, S.Cells.mem(cs), Eng.with(e, oks)), n, o, ws, r) -> {Sy.Shut(ps, q) == True{} : Bool} -> Made(S.Cells.mem(cs), r) -> Ends(True{}, True{}, q, ps, g, x, l, c, z, v, cs, s, p, zs, o, as, None{})

# A TRAP of a helper: the machine says 6, or the helper gave up before, at an array
def Helper.traps(+g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Tr.Acts(), +oks: List<&2, Bool>) -> Type:
  @+q: Ck.Rule -> @+ps: Bl.Spots() -> Gc.Lt(0n, l) -> {Nt.Res.trap{} == Ss.Go.run(n, o, ws, Bl.Lane.state(p, Bl.Space.here(s, S.Cells.mem(cs), Eng.with(e, oks))), Bl.Lane.fs(x)) : Nt.Res} -> Next.end(x, p, Bl.Space.here(s, S.Cells.mem(cs), Eng.with(e, oks)), n, o, ws, Nt.Res.trap{}) ->
    Near.end(x, p, Bl.Space.here(s, S.Cells.mem(cs), Eng.with(e, oks)), n, o, ws, Nt.Res.trap{}) -> Ends.kept(q, x, p, Bl.Space.here(s, S.Cells.mem(cs), Eng.with(e, oks)), n, o, ws, Nt.Res.trap{}) -> {Sy.Shut(ps, q) == True{} : Bool} ->
    Gc.Alt(Ends(True{}, True{}, q, ps, g, x, l, c, z, v, cs, s, p, zs, o, as, Some{Nt.Res.trap{}}), Ends(True{}, True{}, q, ps, g, x, l, c, z, v, cs, s, p, zs, o, as, None{}))

# ALL PREMISES of the law, as one thing
def Given(+g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs()) -> Data:
  Gc.And(Gc.And(Stands(g, x, l, c, z, v, cs, s, p, e, zs, ws, o), Gc.And(Fresh(g, c, v), Sy.Watch.holds(zs, S.Cells.mem(cs), S.Space.lay(s), Sy.Cells.shown(cs), S.Space.watch(s, 0n)))), Gc.And(Tr.Track(as, N.Prog.two(g), z, v, zh, vh, hh), Sy.Hosted(as, False{}, l, N.Prog.two(g), z, v)))

# LAW, open: a lane made the steps as since its call c. Then Native has some answers oks with which its run is this one: for each call d that the run from c with n steps comes to, the machine comes to d on the way as, or on
# a way that goes on from it; and when the run ends with nothing, with no memory or in a trap, so for this end. At the next call, and at an end before it, the law says more (Nexts.all, Quits.all; Nexts.near, Quits.near for the nearest one; Helper.* for a helper that gives up): what First.law of the state needs. The answers are the same for all of them, since they decide which of them there is. zh, vh, hh: where the lane is now
def Turns.law() -> Type:
  @+g: N.Prog -> @+x: Ss.Fix -> @+l: Nat -> @+c: Ss.Call -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+cs: S.Cells -> @+s: S.Space -> @+p: Bl.Where -> @+e: Hp.Eng -> @+zs: Gc.Tree -> @+ws: Bl.Words() -> @+o: Ss.Go -> @+n: Nat ->
    @+as: Tr.Acts() -> @+zh: S.Cpu -> @+vh: Mm.Buffers -> @+hh: N.Halfs() -> Given(g, x, l, c, z, v, cs, s, p, e, zs, ws, o, as, zh, vh, hh) ->
      Sigma<&2, &1, List<&2, Bool>, oks => Comes.all(g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks) & (Nexts.all(g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks) & (Ends.all(g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks) & (Quits.all(g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks) & (Helper.calls(g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks) & (Helper.ends(g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks) & (Helper.traps(g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks) & (Nexts.near(g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks) & Quits.near(g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks))))))))>
