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
import ./lanes_follow.bend as Fo
import ../../../../Compiler/Select/impl.bend as Sl
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/may_memory.bend as Mo
import ../../Machine/proofs/may_answer.bend as An
import ../../Shader/proofs/meaning.bend as Me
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
import ../../Machine/proofs/group.bend as Sc
import ../../Machine/proofs/writes.bend as W
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../Machine/proofs/host/rule.bend as Ru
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

# one schedule goes on where the other one ends
def Along(+as: Tr.Acts(), +bs: Tr.Acts()) -> Data:
  Hp.Ex(Tr.Acts(), r => Gc.Alt({as == List.append(&2, Tr.Act, bs, r) : Tr.Acts()}, {bs == List.append(&2, Tr.Act, as, r) : Tr.Acts()}))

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

# q lets no word of ps be written
def Spot.shut(n: Nat, +q: Ck.Rule, +a: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n++p:
      Bool.not(Ck.Put.ok(q, Nat.add(a, p))) && Spot.shut(p, q, a)

def Shut(ps: Bl.Spots(), +q: Ck.Rule) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case Con{Gc.Spot{+a, +n}, rest}:
      Spot.shut(n, q, a) && Shut(rest, q)

# What holds at each step of the way
# ----------------------------------
#
#   no start    a machine with a fork is at no start of a function
#   touches     a turn touches in the memory only what q allows, and in control only what a turn of the first module may (../../Machine/proofs/may_answer.bend)
#   places      the places ps have the same words in the memory after the step. A word that the memory has not got yet may come with new pages
#   status      after a turn the machine asks nothing (0), or for pages (4) of the memory or of the flat arrays, and its frame is not 0. A turn that ends the run may leave the status of this end
#   asked       behind the steps that the lane has made, the host puts something only when the machine asks: with no question open the next step is a turn
#   marks       and a turn with a mark comes there only behind another one: a scan that the lane is in goes on so

# each of the n half words from i on is the same in the memory of v and of u, when v has it
def Halves.same(n: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +i: Nat) -> Data:
  match n:
    case 0n:
      Unit
    case 1n++p:
      Gc.And(Gc.Alt({Me.Read(v, 1, Gr.U(Nat.add(i, p))) == None{} : Maybe<&2, U32>}, {Me.Read(u, 1, Gr.U(Nat.add(i, p))) == Me.Read(v, 1, Gr.U(Nat.add(i, p))) : Maybe<&2, U32>}), Halves.same(p, v, u, i))

def Places.same(ps: Bl.Spots(), +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Gc.Spot{+a, +n}, rest}:
      Gc.And(Halves.same(Nat.add(n, n), v, u, Nat.add(a, a)), Places.same(rest, v, u))

def Asks(+v: Mm.Buffers) -> Data:
  Hp.Ex(U32, x => Gc.And(S.Control.is(v, 0, x), {U32.is_eq(x, 0) == False{} : Bool}))

# st: the status. more: the way goes on behind this turn
def Status.of(st: Maybe<&2, U32>, more: Bool, asks: Bool) -> Bool:
  match st more:
    case Some{0} _:
      asks
    case Some{4} _:
      asks
    case Some{_} False{}:
      True{}
    case Some{_} True{}:
      False{}
    case None{} _:
      False{}

def Cpu.fp(d: S.Cpu) -> U32:
  match d:
    case S.Cpu{_, fp, _, _, _}:
      fp

def Status(+d: S.Cpu, +u: Mm.Buffers, +more: Bool) -> Data:
  {Status.of(Me.Read(u, 0, 0), more, Ru.Asks.of(Me.Read(u, 0, 0), Some{Cpu.fp(d)}, Me.Read(u, 0, 3), Me.Read(u, 0, 5))) == True{} : Bool}

# old: the lane has made the step already. mark: the step before was a turn with a mark. at: the machine may not be at a start with a fork here. hs: the forks up to the end of the step
def Step.says(a: Tr.Act, +old: Bool, +mark: Bool, +at: Bool, +more: Bool, +q: Ck.Rule, +g: N.Prog, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs()) -> Data:
  match a:
    case Tr.Act.turn{}:
      Gc.And(Bool.pick(Data, at, Gc.Alt({N.Enters(g, d1) == False{} : Bool}, {hs == Nil{} : N.Halfs()}), Unit), Gc.And(Status(d1, u, more),
        Hp.Ex(Tr.Vs(), vs => Gc.And(Tr.From(N.Prog.two(g), vs, d), Gc.And({An.Touches.may(Gr.U(N.Prog.two(g)), T.Code.touches(Ma.Turn(), 0, 0, 0, vs, v)) == True{} : Bool}, Mo.Yes(Mo.Touches.may(q, T.Code.touches(Ma.Turn(), 0, 0, 0, vs, v))))))))
    case Tr.Act.bulk{_, _}:
      Bool.pick(Data, old || mark, Unit, Empty)
    case Tr.Act.host{_}:
      Bool.pick(Data, old, Unit, Asks(v))

def Is.more(all: Bool, as: Tr.Acts()) -> Bool:
  match all as:
    case False{} Nil{}:
      False{}
    case _ _:
      True{}

def Is.mark(a: Tr.Act) -> Bool:
  match a:
    case Tr.Act.bulk{_, _}:
      True{}
    case _:
      False{}

def Is.old(n: Nat) -> Bool:
  match n:
    case 0n:
      False{}
    case 1n+_:
      True{}

# From d and v on, along as. old: how many of its steps the lane has made. Without all, the last turn may come to a start with a fork: there is the next call. hs: the forks from before
def Says(as: Tr.Acts(), +old: Nat, +mark: Bool, +all: Bool, +q: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +d: S.Cpu, +v: Mm.Buffers, +hs: N.Halfs()) -> Data:
  match as:
    case Nil{}:
      Unit
    case Con{+a, +rest}:
      Hp.Ex(S.Cpu, d1 => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), gs => Gc.And(Tr.Step(a, N.Prog.two(g), d, v, d1, u, gs), Gc.And(Step.says(a, Is.old(old), mark, Is.more(all, rest), Is.more(False{}, rest), q, g, d, v, d1, u, List.append(&2, N.Half, hs, gs)),
        Gc.And(Places.same(ps, v, u), Says(rest, Nat.sub(old, 1n), Is.mark(a), all, q, ps, g, d1, u, List.append(&2, N.Half, hs, gs))))))))

# The host
# --------

def Is.first(l: Nat) -> Bool:
  match l:
    case 0n:
      True{}
    case 1n+_:
      False{}

# What the host puts on the way as is what a host puts: an answer stays until the program has read it (N.Break.next; waits: whether there is one), and the pages are those that a host gives (Answers of ./lanes_follow.bend). A lane other
# than the first one has no host
def Hosted(as: Tr.Acts(), +waits: Bool, +l: Nat, +two: Nat, +d: S.Cpu, +v: Mm.Buffers) -> Data:
  match as:
    case Nil{}:
      Unit
    case Con{Tr.Act.host{+w}, rest}:
      Hp.Ex(Bool, b => Gc.And(Gc.And(N.Break.next(waits, v, w, b), Fo.Answers(Is.first(l), Gr.U(N.Pages.most()), v, w)), Hosted(rest, b, l, two, d, w)))
    case Con{Tr.Act.turn{}, rest}:
      Hp.Ex(S.Cpu, d1 => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), gs => Gc.And(Tr.Step(Tr.Act.turn{}, two, d, v, d1, u, gs), Hosted(rest, False{}, l, two, d1, u)))))
    case Con{Tr.Act.bulk{+d1, +u}, rest}:
      Hosted(rest, False{}, l, two, d1, u)

# The law
# -------

# along the schedule as, or a longer one, the machine comes to the call d in the memory of k, in one step or more. next: d is the next call, so the forks of the way wait there, and Says holds on the way
def Arrives(+next: Bool, +q: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +as: Tr.Acts(), +d: Ss.Call, +vs: Bl.Words(), +k: Ss.Here) -> Data:
  Hp.Ex(Tr.Acts(), bs => Hp.Ex(S.Cpu, z2 => Hp.Ex(Mm.Buffers, u => Hp.Ex(Bl.Words(), m => Hp.Ex(S.Space, s2 => Hp.Ex(Nt.Wd, w2 => Hp.Ex(N.Halfs(), hs => Gc.And(Along(as, bs), Gc.And(Gc.Le(1n, List.length(&2, Tr.Act, bs)), Gc.And(Tr.Track(bs, N.Prog.two(g), z, v, z2, u, hs),
    Gc.And(Gc.And(Gc.And(N.Prog.calls(g, l, d, w2, z2, u, S.Cells.with(cs, m), s2), Gc.And(Words.at(g, z2, u, vs), Space.like(s, s2))), Gc.And({k == Bl.Space.here(s2, m, Bl.Here.eng(k)) : Ss.Here}, Gc.And(Prog.has(g, x, u), Gc.And(Engine.is(l, p, u, Bl.Here.eng(k)), Fits(l, g, p, u, m))))), Gc.And(Bool.pick(Data, next, Gc.And(Bl.Forks.at(hs, N.Prog.nums(g), d, m, w2, 0n), Says(bs, List.length(&2, Tr.Act, as), False{}, False{}, q, ps, g, z, v, Nil{})), Unit), N.Stay(N.Lane.others(l, N.Prog.layout(g), cs), m, S.Cells.mem(cs))))))))))))))

# or it comes to the end r of the run. No step at all when the code of c is only this return. next: there is no call before
def Ends(+next: Bool, +q: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +l: Nat, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts(), +r: Nt.Res) -> Data:
  Hp.Ex(Tr.Acts(), bs => Hp.Ex(S.Cpu, z2 => Hp.Ex(Mm.Buffers, u => Hp.Ex(Bl.Words(), m => Hp.Ex(N.Halfs(), hs => Gc.And(Along(as, bs), Gc.And(Tr.Track(bs, N.Prog.two(g), z, v, z2, u, hs),
    Gc.And(Qt.Quits(N.Prog.nums(g), N.Prog.two(g), z2, u, r), Gc.And(Qt.Memory.is(g, m, u), Gc.And(Bool.pick(Data, next, Says(bs, List.length(&2, Tr.Act, as), False{}, True{}, q, ps, g, z, v, Nil{}), Unit), N.Stay(N.Lane.others(l, N.Prog.layout(g), cs), m, S.Cells.mem(cs))))))))))))

def Comes.all(+g: N.Prog, +x: Ss.Fix, +l: Nat, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Tr.Acts(), +oks: List<&2, Bool>) -> Type:
  @+d: Ss.Call -> @+j: Nat -> @+o2: Ss.Go -> @+vs: Bl.Words() -> @+k: Ss.Here -> @+i: Nat -> Gc.Lt(j, n) -> Bl.Calls.at(x, p, Bl.Space.here(s, S.Cells.mem(cs), Eng.with(e, oks)), zs, d, j, o2, vs, k, i, n, o, ws) ->
    Bl.Same.arrays(l, Bl.Space.here(s, S.Cells.mem(cs), e), k) -> Arrives(False{}, Ck.Rule.all(), Nil{}, g, x, l, z, v, cs, s, p, as, d, vs, k)

def Nexts.all(+g: N.Prog, +x: Ss.Fix, +l: Nat, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Tr.Acts(), +oks: List<&2, Bool>) -> Type:
  @+q: Ck.Rule -> @+ps: Bl.Spots() -> @+d: Ss.Call -> @+j: Nat -> @+o2: Ss.Go -> @+vs: Bl.Words() -> @+k: Ss.Here -> @+i: Nat -> Gc.Lt(j, n) -> Bl.Calls.at(x, p, Bl.Space.here(s, S.Cells.mem(cs), Eng.with(e, oks)), zs, d, j, o2, vs, k, i, n, o, ws) ->
    Next.call(x, p, Bl.Space.here(s, S.Cells.mem(cs), Eng.with(e, oks)), n, o, ws, d, j, o2, vs, k) ->
    Goes.kept(q, x, p, Bl.Space.here(s, S.Cells.mem(cs), Eng.with(e, oks)), n, o, ws, j, o2, vs, k) -> {Shut(ps, q) == True{} : Bool} -> Bl.Same.arrays(l, Bl.Space.here(s, S.Cells.mem(cs), e), k) -> Arrives(True{}, q, ps, g, x, l, z, v, cs, s, p, as, d, vs, k)

def Ends.all(+g: N.Prog, +x: Ss.Fix, +l: Nat, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Tr.Acts(), +oks: List<&2, Bool>) -> Type:
  @+r: Nt.Res -> {r == Ss.Go.run(n, o, ws, Bl.Lane.state(p, Bl.Space.here(s, S.Cells.mem(cs), Eng.with(e, oks))), Bl.Lane.fs(x)) : Nt.Res} -> Qt.Is.end(r, l) -> Qt.End.arrays(l, S.Cells.mem(cs), r) -> Ends(False{}, Ck.Rule.all(), Nil{}, g, l, z, v, cs, as, r)

def Quits.all(+g: N.Prog, +x: Ss.Fix, +l: Nat, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Tr.Acts(), +oks: List<&2, Bool>) -> Type:
  @+q: Ck.Rule -> @+ps: Bl.Spots() -> @+r: Nt.Res -> {r == Ss.Go.run(n, o, ws, Bl.Lane.state(p, Bl.Space.here(s, S.Cells.mem(cs), Eng.with(e, oks))), Bl.Lane.fs(x)) : Nt.Res} -> Next.end(x, p, Bl.Space.here(s, S.Cells.mem(cs), Eng.with(e, oks)), n, o, ws, r) ->
    Ends.kept(q, x, p, Bl.Space.here(s, S.Cells.mem(cs), Eng.with(e, oks)), n, o, ws, r) -> {Shut(ps, q) == True{} : Bool} -> Qt.Is.end(r, l) -> Qt.End.arrays(l, S.Cells.mem(cs), r) -> Ends(True{}, q, ps, g, l, z, v, cs, as, r)

# ALL PREMISES of the law, as one thing
def Given(+g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs()) -> Data:
  Gc.And(Stands(g, x, l, c, z, v, cs, s, p, e, zs, ws, o), Gc.And(Tr.Track(as, N.Prog.two(g), z, v, zh, vh, hh), Hosted(as, False{}, l, N.Prog.two(g), z, v)))

# LAW, open: a lane made the steps as since its call c. Then Native has some answers oks with which its run is this one: for each call d that the run from c with n steps comes to, the machine comes to d on the way as, or on
# a way that goes on from it; and when the run ends with nothing, with no memory or in a trap, so for this end. At the next call, and at an end before it, the law says more (Nexts.all, Quits.all): what First.law of the state needs. The answers are the same for all four, since they decide which of them there is. zh, vh, hh: where the lane is now
def Turns.law() -> Type:
  @+g: N.Prog -> @+x: Ss.Fix -> @+l: Nat -> @+c: Ss.Call -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+cs: S.Cells -> @+s: S.Space -> @+p: Bl.Where -> @+e: Hp.Eng -> @+zs: Gc.Tree -> @+ws: Bl.Words() -> @+o: Ss.Go -> @+n: Nat ->
    @+as: Tr.Acts() -> @+zh: S.Cpu -> @+vh: Mm.Buffers -> @+hh: N.Halfs() -> Given(g, x, l, c, z, v, cs, s, p, e, zs, ws, o, as, zh, vh, hh) ->
      Sigma<&2, &1, List<&2, Bool>, oks => Comes.all(g, x, l, z, v, cs, s, p, e, zs, ws, o, n, as, oks) & (Nexts.all(g, x, l, z, v, cs, s, p, e, zs, ws, o, n, as, oks) & (Ends.all(g, x, l, z, v, cs, s, p, e, ws, o, n, as, oks) & Quits.all(g, x, l, z, v, cs, s, p, e, ws, o, n, as, oks)))>
