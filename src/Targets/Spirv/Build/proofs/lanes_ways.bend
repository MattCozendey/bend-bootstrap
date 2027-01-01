import Base
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/checked_grows.bend as Cg
import ../../../../Compiler/Native/proofs/hop.bend as Ho
import ../../../../Compiler/Native/proofs/passes.bend as P
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_funs.bend as Fu
import ../../../../Compiler/Select/impl.bend as Sl
import ../../Model/shared/memory.bend as Mm
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/may_loose.bend as Lo
import ../../Machine/proofs/host/mark.bend as Mk
import ../../Machine/proofs/host/model.bend as Md
import ../../Code/impl.bend as Cd
import ../../Link/impl.bend as Lk
import ../../Link/proofs/rel.bend as Lr
import ../../../shared/place.bend as Pl
import ../../Link/proofs/state.bend as St
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/block.bend as Lb
import ../../Link/proofs/control.bend as Ct
import ../../Link/proofs/ins.bend as I
import ../../Link/proofs/ins_hop.bend as H
import ../../Link/proofs/ins_walk.bend as Wk
import ../../Link/proofs/layout.bend as Ly
import ../../Link/proofs/ruled_ins.bend as Iq
import ../../Link/proofs/ruled_ins_hop.bend as Hr
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/lanes.bend as Rl
import ../../Link/proofs/ruled_ins_walk.bend as Wr
import ../../Link/proofs/lane_start.bend as Ls
import ../../Model/impl.bend as Sv
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lane_twice.bend as Tw
import ./lanes_block.bend as Bl
import ./lanes_quits.bend as Qt
import ./lanes_track.bend as Tr
import ./lanes_follow.bend as Fo
import ./lanes_says.bend as Sy
import ./alone_wider.bend as Aw
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss

# The way of a lane from the first instruction of a function
# ==========================================================
#
# UNFINISHED: Ways.law is a statement without a proof. It is `follows` of ../../Link/proofs/ruled_ins_turns.bend for the way that a lane really makes: a schedule that it has made since the start of a function f, and one that goes on from it. Turns.law of
# ./lanes_turns.bend comes from it for the calls of a program; the functions of the runtime take it as it is.

# f is no function with a mark, and no scan is open. A lane is never where Rt.scan is after some of its rounds, and a scan that starts beside an open one goes on with that one (../../Link/proofs/scan_rounds.bend)
def Fresh(+f: Nt.Fn, +two: Nat, +v: Mm.Buffers) -> Data:
  Gc.And({Ly.Fn.is_bulk(f) == False{} : Bool}, N.Scan.none(v, two))

# the buffers with 0 in the word 1 of control. The model makes a step only when it is 0, and the module of many lanes has another number there, which it reads only from the host. So what Native knows of the lane is said of these buffers (Begin of ./lanes_follow.bend starts the model with them)
def One(+v: Mm.Buffers) -> Mm.Buffers:
  Sv.Spirv.with_control(v, 1, 0)

# the machine z with the slice v is before the first instruction of f, with the words us and the memory st. Its buffers have whole pages (Starts of ./lanes_follow.bend)
def Begins(+ev: I.Env, +st: I.St, +f: Nt.Fn, +us: Bl.Words(), +z: S.Cpu, +v: Mm.Buffers) -> Data:
  Gc.And(Ls.Stands(ev, st, One(v)), Gc.And(Fresh(f, Nat.double(I.Env.top(ev)), v), Gc.And(Gc.And(I.Env.pe(ev, v), Fo.Paged(Md.Has.host(I.Env.most(ev)), Nat.double(I.Env.top(ev)), v)), Hp.Ex(Bool, bank => Hp.Ex(U32, at_f => Gc.And(St.Words(us, I.Env.n(ev), v, 0, Fr.Fp(1n, I.Env.top(ev), bank)), Gc.And(Lr.Place.at(I.Env.n(ev), f, at_f),
    {z == S.Cpu{U32.inc(at_f), Gr.U(Fr.Fp(1n, I.Env.top(ev), bank)), Gr.U(Fr.Alt(1n, I.Env.top(ev), bank)), 1, 4294967295} : S.Cpu})))))))

# it is before the return of the word w, in some function
def Returns(+ev: I.Env, +st: I.St, +w: Nt.Wd, +z: S.Cpu, +v: Mm.Buffers) -> Data:
  Hp.Ex(Bool, bank => Hp.Ex(U32, pc => Hp.Ex(Nt.Fn, f => Hp.Ex(Bl.Words(), us => Hp.Ex(U32, kc => Hp.Ex(Cd.Ref, re => Hp.Ex(List<&2, Cd.Instr>, xs =>
    Gc.And({z == S.Cpu{pc, Gr.U(Fr.Fp(1n, I.Env.top(ev), bank)), Gr.U(Fr.Alt(1n, I.Env.top(ev), bank)), 1, 4294967295} : S.Cpu}, Gc.And(H.SI(I.Env.at(ev, f), H.Low(), bank, us, st, One(v)),
      Gc.And(Lb.Block(Con{Cd.Instr{Ma.Op.return{}, re, Cd.Ref.any{}, 0, Cd.Word32.k{0}}, xs}, I.Env.n(I.Env.at(ev, f)), v, pc, kc), Ct.RefHolds(I.Env.two(ev), re, I.Env.n(I.Env.at(ev, f)), w, v, Fr.Fp(1n, I.Env.top(ev), bank))))))))))))

# the lane is where Native goes. two: the width of a frame
def Meets(a: Wk.Aim, +ev: I.Env, +two: Nat, +z: S.Cpu, +v: Mm.Buffers) -> Data:
  match a:
    case Wk.Aim.stop{P.Stop{_, +f, +us, Nt.State{+m, +gs, +pg, _, _}}}:
      Begins(ev, I.St{m, gs, pg}, f, us, z, v)
    case Wk.Aim.last{+w, Nt.State{+m, +gs, +pg, _, _}}:
      Returns(ev, I.St{m, gs, pg}, w, z, v)
    case Wk.Aim.trap{}:
      S.Control.is(v, 0, 6)

# another function comes in one step or more, and the last one is a turn with no mark
def Far(a: Wk.Aim, +bs: Tr.Acts()) -> Data:
  match a:
    case Wk.Aim.stop{_}:
      Gc.And(Gc.Le(1n, List.length(&2, Tr.Act, bs)), {Tr.Ends.turn(bs) == True{} : Bool})
    case Wk.Aim.last{_, _}:
      Unit
    case Wk.Aim.trap{}:
      Unit

# How many turns
# --------------

# the turns, without the answers of the host
def Turns(as: Tr.Acts()) -> Nat:
  match as:
    case Nil{}:
      0n
    case Con{Tr.Act.host{_}, rest}:
      Turns(rest)
    case Con{_, rest}:
      1n+Turns(rest)

# A call of Rt.scan or Rt.slide is one step in the model of the link, and many turns of the lane. A mark has two numbers that go down one after the other (Less of ./lanes_bulk_fn.bend): the rounds that are left, and the words that are still to copy. Both are words. The lane makes a
# round with the turns that move cells, or with the plain code of the function, which calls no mark: such a round is a run of fewer than Top() steps of Native
def Top() -> Nat:
  U32.to_nat(4294967295)

def Marked.most(+fs: P.Fs()) -> Nat:
  +w = Top()
  Nat.mul(Nat.add(Iq.BoundPrev(0n, w, fs), w), w)

# the turns of a run of nf steps of Native from one function to the next, when a marked call takes h turns at most; and the turns of the way, which comes to nf functions at most
def Most.of(+h: Nat, +nf: Nat, +fs: P.Fs()) -> Nat:
  Nat.mul(1n+nf, 2n+Iq.BoundPrev(h, 1n+nf, fs))

def Most(+nf: Nat, +ev: I.Env) -> Nat:
  Most.of(Marked.most(I.Env.fs(ev)), nf, I.Env.fs(ev))

# all functions of the linked program
def New(x: Ss.Fix) -> P.Fs():
  match x:
    case Ss.Fix{+y, _, _, +st, +ps}:
      Aw.All(y, st, ps)

# the most turns of a run of Native of n steps
def Bound(+x: Ss.Fix, +n: Nat) -> Nat:
  Most.of(Marked.most(New(x)), n, New(x))

# The first mark
# --------------

# A turn that comes next at a place with the mark of Rt.scan or Rt.slide. group: the module of many lanes, which makes the one with the cells. The module of one lane makes the plain one, but for a cell that is half moved
def Cells.at(a: Tr.Act, group: Bool, +two: Nat, +z: S.Cpu, +v: Mm.Buffers) -> Data:
  match a group:
    case Tr.Act.turn{} True{}:
      {Mk.At(v, Sy.Cpu.pc(z)) == False{} : Bool}
    case Tr.Act.bulk{_, _} False{}:
      {Mk.Whole(v, two) == False{} : Bool}
    case _ _:
      Unit

# the lane is at z with v behind the first n acts of bs
def Cells(n: Nat, bs: Tr.Acts(), +group: Bool, +two: Nat, +z: S.Cpu, +v: Mm.Buffers) -> Data:
  match n bs:
    case 1n+p Con{_, rest}:
      Cells(p, rest, group, two, z, v)
    case 0n Con{a, _}:
      Cells.at(a, group, two, z, v)
    case _ _:
      Unit

# No start of a function on the way
# ---------------------------------

# the lane is at the start of one of fns, and in no call of the runtime: N.Enters for the functions of a program
def Enters(n: Lr.Nums, +fns: List<&2, Nt.Fn>, d: S.Cpu) -> Bool:
  match d:
    case S.Cpu{pc, _, _, sp, _}:
      U32.is_eq(sp, 1) && N.Starts.nums(n, fns, pc)

def Fns.has(fns: List<&2, Nt.Fn>, +f: Nt.Fn) -> Bool:
  match fns:
    case Nil{}:
      False{}
    case Con{g, rest}:
      Nt.Fn.is_eq(g, f) || Fns.has(rest, f)

# The function f with the words us goes on with others, m of them, and then comes to e at once. None of these is one of fns, or it comes right behind the function that collects, which goes back to the function that asked for room (Tw.Asked). That one has a word at least, that of its frame
def Alone.run(m: Nat, +fns: List<&2, Nt.Fn>, +fs: P.Fs(), +n: Nat, +f: Nt.Fn, +us: Bl.Words(), +s: Nt.State, +e: Nt.Res) -> Data:
  match m:
    case 0n:
      Hp.Ex(Nt.Ins, c => Gc.And({Wk.Code(f, us, fs) == Some{c} : Maybe<&2, Nt.Ins>}, {Ho.run(n, c, us, s, fs) == e : Nt.Res}))
    case 1n+m0:
      Hp.Ex(Nt.Ins, c => Hp.Ex(Nat, j => Hp.Ex(Nt.Fn, g => Hp.Ex(Bl.Words(), ws => Hp.Ex(Nt.State, t => Gc.And({Wk.Code(f, us, fs) == Some{c} : Maybe<&2, Nt.Ins>}, Gc.And({Ho.run(n, c, us, s, fs) == Ho.tail(j, g, ws, t) : Nt.Res},
        Gc.And(Gc.Alt({Fns.has(fns, g) == False{} : Bool}, Hp.Ex(Nt.Wd, v => Hp.Ex(Bl.Words(), vs => Hp.Ex(Nt.Wd, w => Tw.Asked(fs, f, Con{v, vs}, w, us, g))))), Alone.run(m0, fns, fs, j, g, ws, t, e)))))))))

# the end of the last function before the aim
def Aim.goal(a: Wk.Aim) -> Nt.Res:
  match a:
    case Wk.Aim.stop{P.Stop{j, f, us, s}}:
      Ho.tail(j, f, us, s)
    case Wk.Aim.last{w, s}:
      Ho.done(w, s)
    case Wk.Aim.trap{}:
      Nt.Res.trap{}

# the lane is at no start of one of fns behind the turn from d, or the turn came back from a collection; and it is in its call
def Clear.turn(+n: Lr.Nums, +fns: List<&2, Nt.Fn>, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu) -> Data:
  Gc.And(Gc.Alt({Enters(n, fns, d1) == False{} : Bool}, Tr.Backs(True{}, two, d, v)), N.Above(d1))

# all: of the last turn too
def Clear.at(a: Tr.Act, rest: Tr.Acts(), all: Bool, +n: Lr.Nums, +fns: List<&2, Nt.Fn>, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu) -> Data:
  match a rest all:
    case Tr.Act.turn{} Nil{} False{}:
      Unit
    case Tr.Act.turn{} _ _:
      Clear.turn(n, fns, two, d, v, d1)
    case _ _ _:
      Unit

def Clear(as: Tr.Acts(), +all: Bool, +n: Lr.Nums, +fns: List<&2, Nt.Fn>, +two: Nat, +d: S.Cpu, +v: Mm.Buffers) -> Data:
  match as:
    case Nil{}:
      Unit
    case Con{+a, +rest}:
      Hp.Ex(S.Cpu, d1 => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), gs => Gc.And(Tr.Step(a, two, d, v, d1, u, gs), Gc.And(Clear.at(a, rest, all, n, fns, two, d, v, d1), Clear(rest, all, n, fns, two, d1, u))))))

# the way to a function that comes ends at a start, each other one does not
def Is.end(a: Wk.Aim) -> Bool:
  match a:
    case Wk.Aim.stop{_}:
      False{}
    case _:
      True{}

# The counts of the pages
# -----------------------

# the word i says how many pages the buffer b has
def Count.true(+v: Mm.Buffers, +i: U32, +b: U32) -> Data:
  Hp.Ex(U32, p => Gc.And(S.Control.is(v, i, p), Fo.Pages(v, b, p)))

# a turn that reads one of the two counts finds the true one
def Looks(a: Tr.Act, +two: Nat, +d: S.Cpu, +v: Mm.Buffers) -> Data:
  match a:
    case Tr.Act.turn{}:
      Hp.Ex(Tr.Vs(), vs => Gc.And(Tr.From(two, vs, d), Gc.And(Gc.Alt({Lo.Touches.pages(Fo.Turn.touches(vs, v)) == False{} : Bool}, Count.true(v, 34, 1)), Gc.Alt({Lo.Touches.arrays(Fo.Turn.touches(vs, v)) == False{} : Bool}, Count.true(v, 38, 2)))))
    case _:
      Unit

# from d and v on, along as. The word 34 never says more pages than there are, when no answer of the host waits
def Counted(as: Tr.Acts(), +waits: Bool, +two: Nat, +d: S.Cpu, +v: Mm.Buffers) -> Data:
  match as:
    case Nil{}:
      Unit
    case Con{+a, +rest}:
      Hp.Ex(S.Cpu, d1 => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), gs => Hp.Ex(Bool, b => Gc.And(Gc.And(Tr.Step(a, two, d, v, d1, u, gs), Sy.Waits(a, waits, v, u, b)), Gc.And(Looks(a, two, d, v), Gc.And(Bool.pick(Data, b, Unit, N.Counted(u)), Counted(rest, b, two, d1, u))))))))

# No answer of the host comes right behind another one. With two of them the count may be too small: the memory gets longer while an answer waits, and then the program writes the number in that answer
def Single(as: Tr.Acts()) -> Data:
  match as:
    case Con{Tr.Act.host{_}, Con{Tr.Act.host{_}, _}}:
      Empty
    case Con{_, rest}:
      Single(rest)
    case Nil{}:
      Unit

# A driver that gives what it has
# -------------------------------

# When the program asked for y pages and there is room for them below the most of the driver, it has them now
def Fills(+most: U32, +v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.Alt(S.Control.is(v, 0, 0), Hp.Ex(U32, b => Hp.Ex(U32, y => Hp.Ex(U32, p => Hp.Ex(U32, q => Gc.And(Gc.And(S.Control.is(v, 3, b), S.Control.is(v, 4, y)), Gc.And(Gc.And(Fo.Pages(v, b, p), Fo.Pages(w, b, q)),
    Gc.Alt(Gc.Lt(U32.to_nat(most), Nat.add(U32.to_nat(p), U32.to_nat(y))), Gc.Le(Nat.add(U32.to_nat(p), U32.to_nat(y)), U32.to_nat(q))))))))))

# so does each answer on the way as
def Gives(as: Tr.Acts(), +most: U32, +two: Nat, +d: S.Cpu, +v: Mm.Buffers) -> Data:
  match as:
    case Nil{}:
      Unit
    case Con{Tr.Act.host{+w}, rest}:
      Gc.And(Fills(most, v, w), Gives(rest, most, two, d, w))
    case Con{Tr.Act.turn{}, rest}:
      Hp.Ex(S.Cpu, d1 => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), gs => Gc.And(Tr.Step(Tr.Act.turn{}, two, d, v, d1, u, gs), Gives(rest, most, two, d1, u)))))
    case Con{Tr.Act.bulk{+d1, +u}, rest}:
      Gives(rest, most, two, d1, u)

# What a user may ask for
# -----------------------

# fns: that the lane comes to no start of one of these functions, when the run of Native does not. counts: that the program reads true counts, for the first lane, when the schedule is Single
type Want is Data:
  Want{fns: Maybe<&2, List<&2, Nt.Fn>>, counts: Bool}

def Want.none() -> Want:
  Want{None{}, False{}}

# both are at one place
def Meet(+a: Maybe<&2, U32>, b: Maybe<&2, U32>) -> Bool:
  match b:
    case Some{+at}:
      N.Place.is(a, U32.inc(at))
    case None{}:
      False{}

# each of fns is g, or it is at another place
def Off.at(fns: List<&2, Nt.Fn>, +ps: Pl.Places, +g: Nt.Fn) -> Bool:
  match fns:
    case Nil{}:
      True{}
    case Con{+f, rest}:
      (Nt.Fn.is_eq(f, g) || Bool.not(Meet(Pl.Places.get(ps, Lk.Fn.key(f), 5), Pl.Places.get(ps, Lk.Fn.key(g), 5)))) && Off.at(rest, ps, g)

def Off(n: Lr.Nums, +fns: List<&2, Nt.Fn>, +g: Nt.Fn) -> Bool:
  match n:
    case Lr.Nums{+ps, _, _}:
      Off.at(fns, ps, g)

# no function of the program is at the place of another one that is in fns
def Apart(fs: List<&2, Nt.Fun>, +n: Lr.Nums, +fns: List<&2, Nt.Fn>) -> Bool:
  match fs:
    case Nil{}:
      True{}
    case Con{Nt.Fun{+g, _, _}, rest}:
      Off(n, fns, g) && Apart(rest, n, fns)

# the program has each of fns
def Known(fns: List<&2, Nt.Fn>, +fs: P.Fs()) -> Bool:
  match fns:
    case Nil{}:
      True{}
    case Con{+f, rest}:
      Maybe.is_some(&2, Nt.Fun, Nt.Fun.find(fs, f)) && Known(rest, fs)

# The run of Native comes to none of fns. The machine knows a function by its place, so each of fns is one of the program, and no other function has its place
def Want.alone(m: Maybe<&2, List<&2, Nt.Fn>>, +a: Wk.Aim, +ev: I.Env, +f: Nt.Fn, +us: Bl.Words(), +nf: Nat, +s: Nt.State) -> Data:
  match m:
    case None{}:
      Unit
    case Some{+fns}:
      Gc.And(Hp.Ex(Nat, i => Alone.run(i, fns, I.Env.fs(ev), nf, f, us, s, Aim.goal(a))), Gc.And({Known(fns, I.Env.fs(ev)) == True{} : Bool}, {Apart(I.Env.fs(ev), I.Env.n(ev), fns) == True{} : Bool}))

# what it has to show. s: the state at the start
def Want.given(w: Want, +a: Wk.Aim, +l: Nat, +ev: I.Env, +f: Nt.Fn, +us: Bl.Words(), +nf: Nat, +s: Nt.State, +as: Tr.Acts()) -> Data:
  match w:
    case Want{+m, +c}:
      Gc.And(Want.alone(m, a, ev, f, us, nf, s), Bool.pick(Data, c, Gc.And({Sy.Is.first(l) == True{} : Bool}, Single(as)), Unit))

def Want.clear(m: Maybe<&2, List<&2, Nt.Fn>>, +a: Wk.Aim, +ev: I.Env, +two: Nat, +z: S.Cpu, +v: Mm.Buffers, +bs: Tr.Acts()) -> Data:
  match m:
    case None{}:
      Unit
    case Some{+fns}:
      Clear(bs, Is.end(a), I.Env.n(ev), fns, two, z, v)

# what it gets, of the way bs
def Want.gets(w: Want, +a: Wk.Aim, +ev: I.Env, +two: Nat, +z: S.Cpu, +v: Mm.Buffers, +bs: Tr.Acts()) -> Data:
  match w:
    case Want{+m, +c}:
      Gc.And(Want.clear(m, a, ev, two, z, v, bs), Bool.pick(Data, c, Counted(bs, False{}, two, z, v), Unit))

# The law
# -------

# Along the schedule as from z and v, or a longer one, in no more turns than Most, and with Says on the way. group: the turn that comes behind as at a mark is that of the module of many lanes, or that of the module of one (Cells). zh, vh: the end of as
def Reaches(+w: Want, +group: Bool, +a: Wk.Aim, +ev: I.Env, +q: Ck.Rule, +ps: Bl.Spots(), +two: Nat, +nf: Nat, +z: S.Cpu, +v: Mm.Buffers, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers) -> Data:
  Hp.Ex(Tr.Acts(), bs => Hp.Ex(S.Cpu, z2 => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), hs => Gc.And(Gc.And(Sy.Along(as, bs), Gc.And(Gc.Le(Turns(bs), Most(nf, ev)), Cells(List.length(&2, Tr.Act, as), bs, group, two, zh, vh))), Gc.And(Far(a, bs), Gc.And(Tr.Track(bs, two, z, v, z2, u, hs),
    Gc.And(Meets(a, ev, two, z2, u), Gc.And(Sy.Says(bs, List.length(&2, Tr.Act, as), False{}, q, ps, two, z, v), Want.gets(w, a, ev, two, z, v, bs))))))))))

# A no among the answers oks comes only when a driver with most pages has no room, if each answer on the way is one of such a driver (Gives). For the first lane
def Fair.all(+l: Nat, +ev: I.Env, +st: I.St, +us: Bl.Words(), +c: Nt.Ins, +z: S.Cpu, +v: Mm.Buffers, +nf: Nat, +q: Ck.Rule, +as: Tr.Acts(), +oks: List<&2, Bool>) -> Type:
  @+most: U32 -> {Sy.Is.first(l) == True{} : Bool} -> {U32.is_lt(most, 65536) == True{} : Bool} -> Gives(as, most, Nat.double(I.Env.top(ev)), z, v) -> Cg.Fair(q, U32.to_nat(most), nf, c, us, I.St.nt(st, ev, oks), I.Env.fs(ev))

def Aims.all(+l: Nat, +group: Bool, +ev: I.Env, +st: I.St, +f: Nt.Fn, +us: Bl.Words(), +c: Nt.Ins, +z: S.Cpu, +v: Mm.Buffers, +nf: Nat, +q: Ck.Rule, +ps: Bl.Spots(), +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +oks: List<&2, Bool>) -> Type:
  @+a: Wk.Aim -> @+w: Want -> Want.given(w, a, l, ev, f, us, nf, I.St.nt(st, ev, oks), as) -> Wr.To(q, a, Hr.HopRun(q, nf, c, us, st, ev, oks), I.Env.fs(ev)) -> Reaches(w, group, a, ev, q, ps, Nat.double(I.Env.top(ev)), nf, z, v, as, zh, vh)

# the rule asks that the heap is right at each mark. Without that the run of Native may go through Rt.scan on a heap that is not right, where the turns with the cells do something else (../../Link/proofs/scan_apart.bend)
def Marked(+q: Ck.Rule) -> Data:
  {Ck.Marked(q, Nt.Fn.rt{11n}) == True{} : Bool}

# The premise Iq.Runs of the law: the program has the functions of the collector that a mark stands for (Rt.scan, and the words to which Rl.Slide.code goes) and those that they call. Without it another code may stand under these numbers. LEMMA: a program that has the functions of the
# runtime of a lane has them
def runs.of(+y: Rt.Layout, +fs: P.Fs(), +h: Gc.Funs.in(Rl.Runtime.funs(y), fs)) -> Iq.Runs(fs):
  +ds = Rl.Runtime.funs(y)
  ((Fu.find(ds, 9n, Rt.Fun.copy(), fs, h, {==}), (Fu.find(ds, 10n, Rt.Fun.move(), fs, h, {==}), Fu.find(ds, 103n, Rt.Fun.follow(), fs, h, {==}))),
    (Fu.find(ds, 11n, Rt.Fun.scan(), fs, h, {==}), Fu.find(ds, 12n, Nt.Fun{Nt.Fn.rt{12n}, 2n, Rl.Slide.code()}, fs, h, {==})))

# LAW, open. l: the lane; group: which module it goes on with; c: the code of f; nf: steps of Native. The lane made the steps as since the start of f. Then Native has some answers oks, the same for all aims: where its run under the rule q goes, there the lane is on the way as, or on one that
# goes on from it. gs: the answers of the host that the walk had
def Ways.law() -> Type:
  @+l: Nat -> @+group: Bool -> @+ev: I.Env -> @+st: I.St -> @+f: Nt.Fn -> @+us: Bl.Words() -> @+c: Nt.Ins -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+nf: Nat -> @+q: Ck.Rule -> @+ps: Bl.Spots() -> @+as: Tr.Acts() -> @+zh: S.Cpu -> @+vh: Mm.Buffers -> @+hh: N.Halfs() ->
    {I.Env.xs(ev) == Nil{} : Md.Bytes()} -> {Md.Plain(I.Env.most(ev)) == False{} : Bool} -> {Md.Has.host(I.Env.most(ev)) == Lr.Nums.has_host(I.Env.n(ev)) : Bool} -> {Sy.Is.first(l) == Lr.Nums.has_host(I.Env.n(ev)) : Bool} -> Marked(q) -> Iq.Runs(I.Env.fs(ev)) -> {Wk.Code(f, us, I.Env.fs(ev)) == Some{c} : Maybe<&2, Nt.Ins>} ->
      Begins(ev, st, f, us, z, v) -> Tr.Track(as, Nat.double(I.Env.top(ev)), z, v, zh, vh, hh) -> Sy.Hosted(as, False{}, l, Nat.double(I.Env.top(ev)), z, v) -> {Sy.Shut(ps, q) == True{} : Bool} ->
        Sigma<&2, &1, List<&2, Bool>, oks => Fair.all(l, ev, st, us, c, z, v, nf, q, as, oks) & Aims.all(l, group, ev, st, f, us, c, z, v, nf, q, ps, as, zh, vh, oks)>
