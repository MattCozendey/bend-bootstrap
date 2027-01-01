# The walk of the state meets the next call
# =========================================
#
# For each jump that ends a call (Own.next of ./lanes_next_call.bend): the state says of a lane that it made some turns since its call c (N.Since). When one more turn comes to the start of a function
# of the program, then this is the start of the call e that the program makes there: the machine, its words, its memory and its watched forks are as N.Prog.calls says it, and Flow goes from c to e.
# NOT EACH START IS A NEW CALL: after a collection the function starts again (Returned).
#
#   Next        what is so at a call d that the lane comes to from the call c, with one block of Flow
#   First.law   a premise here, of ./lanes_turns.bend and ./lanes_block.bend. When a lane is at the start of a function, a run of c is wrong, or the lane came back from a collection, or it came to the next call
#   Meets.law   the law that a jump uses, proven from First.law. The way (On of ./lanes_track.bend) may go through more calls than one: so Flow goes from c to e by some blocks

import Base
import ./wrong_near.bend as Wn
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_below.bend as Be
import ../../../../Compiler/Select/proofs/sim_then.bend as Th
import ../../Model/shared/memory.bend as Mm
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/lane_collect.bend as Lc
import ../../../../Compiler/Runtime/proofs/lane_code.bend as Lq
import ../../../../Compiler/Runtime/proofs/gc_went.bend as Gw
import ./lanes_aims.bend as Ai
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_block.bend as Bl
import ./lanes_turns.bend as Tu
import ./lanes_says.bend as Sy
import ./lanes_track.bend as Tr
import ./lanes_hosted.bend as Ho
import ./lane_named.bend as Nm
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Select/proofs/run_flow.bend as Rf
import ./lanes_quits.bend as Qt
import ./path_ways.bend as Pw

# Blocks
# ------

# From the start of the call c, where Flow is at s, to the state u, which goes over into the call d by one step: as Ends.call of ./lanes_block.bend. It is Far of ./lanes_far.bend, but for Ends.in: u may also evaluate a pair, and then
# d is Rt.eval of its value, which is no call at the end of a block. aw: c gives no value to a frame. When it does, no step before u leaves the block (Path of ./path_ways.bend)
def Goes(+aw: Bool, +bs: S.Blocks(), +i: Nat, +u: Fl.State, +s: Fl.Step, +d: Ss.Call) -> Data:
  Gc.And(Pw.Path(aw, i, bs, s, u), Gc.And({Fl.State.step(bs, u) == Ss.Call.step(bs, d) : Fl.Step}, Th.Ends.in(u, d)))

# LEMMA: without what it says of the block
def goes.plain(+aw: Bool, +bs: S.Blocks(), +i: Nat, +u: Fl.State, +s: Fl.Step, +d: Ss.Call, h: Goes(aw, bs, i, u, s, d)) -> Gc.And(Ss.Path(i, bs, s, u), Gc.And({Fl.State.step(bs, u) == Ss.Call.step(bs, d) : Fl.Step}, Th.Ends.in(u, d))):
  ((p, _), r) = h
  (p, r)

# or c goes over into d, and Flow stands where it was: as Ends.pass there. Rt.eval, Rt.apply and Rt.call do this, also when Rt.eval gives a value that is there to a frame. That is a new call for the lane, since the frame has its
# value then
def Hop(+bs: S.Blocks(), +c: Ss.Call, +d: Ss.Call) -> Data:
  Gc.Alt(Hp.Ex(Nat, i => Hp.Ex(Fl.State, u => Gc.And(Goes(Pw.Call.away(c), bs, i, u, Ss.Call.step(bs, c), d), Be.Keeps(bs, c)))), Gc.And({Ss.Call.step(bs, c) == Ss.Call.step(bs, d) : Fl.Step}, Th.Goes.over(c, d)))

# A lane at the start of the call c: w is the word of its frames in the memory m, s its space, and its watched frames hold the trees zs
type Pose is Data:
  Pose{c: Ss.Call, w: Nt.Wd, m: List<&2, Nt.Wd>, s: S.Space, zs: Gc.Tree}

def Pose.call(a: Pose) -> Ss.Call:
  match a:
    case Pose{c, _, _, _, _}:
      c

def Pose.mem(a: Pose) -> List<&2, Nt.Wd>:
  match a:
    case Pose{_, _, m, _, _}:
      m

# the word before the watched ones
def Space.list(s: S.Space) -> Nat:
  match s:
    case S.Space{_, _, base, _, _, _}:
      Nat.sub(base, S.Watch.words())

# two words that are no pointers to one place
def Apart(w: Nt.Wd, x: Nt.Wd) -> Data:
  match w x:
    case Nt.Wd.ptr{_, _, +a, _} Nt.Wd.ptr{_, _, +b, _}:
      {Nat.is_eq(a, b) == False{} : Bool}
    case _ _:
      Unit

def Lacks(xs: Bl.Words(), +w: Nt.Wd) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{+x, rest}:
      Gc.And(Apart(w, x), Lacks(rest, w))

# a call d with more frames than waited at c has made its frame: it is at the place of none of the i watched words
def Frames.new(+ws0: Nat, +i: Nat, +c: Ss.Call, +d: Ss.Call, +w2: Nt.Wd, +n: Bl.Words()) -> Data:
  Gc.Alt(Gc.Le(Bl.Len(S.Call.frames(d)), Bl.Len(Bl.Call.below(c))), Lacks(Hp.Mem.words(i, n, 1n+ws0), w2))

# as Bl.Same.cells, with the words of the frames
def Cells.moved(+ws0: Nat, +i: Nat, +c: Ss.Call, +w: Nt.Wd, +m: Bl.Words(), +d: Ss.Call, +w2: Nt.Wd, +n: Bl.Words()) -> Data:
  Gc.And(Hp.Ex(Gw.Steps(), ss => Gc.And(Gc.Le(Bl.Len(Bl.Call.below(c)), Bl.Len(S.Call.frames(d))), Gc.And({Hp.Mem.words(i, n, 1n+ws0) == Bl.Moved(ss, Hp.Mem.words(i, m, 1n+ws0)) : Bl.Words()},
    {Bl.Downs(Bl.Len(Bl.Call.below(c)), n, N.Frame.down(Nat.sub(Bl.Len(S.Call.frames(d)), Bl.Len(Bl.Call.below(c))), n, w2)) == Bl.Moved(ss, Bl.Downs(Bl.Len(Bl.Call.below(c)), m, Bl.Call.under(c, m, w))) : Bl.Words()}))), Frames.new(ws0, i, c, d, w2, n))

# From one call to the next the lane keeps its places, and the cells of all its watched frames
def Stays(a: Pose, b: Pose) -> Data:
  match a b:
    case Pose{+c, +w, +m, +s, +zs} Pose{+d, +w2, +n, +s2, +ys}:
      Gc.And(Tu.Space.like(s, s2), Gc.And({ys == zs : Gc.Tree}, Cells.moved(Space.list(s), Gc.Tree.count(zs), c, w, m, d, w2, n)))

# the call gives a value to a frame
def Takes(c: Ss.Call) -> Bool:
  match c:
    case Ss.Call.block{_, Fl.Way.frame{}, _, _}:
      True{}
    case _:
      False{}

# from the call of a to that of b by n blocks, each of which ends with a good call. Those on the way give no value to a frame: the lane would have seen it
def Blocks(n: Nat, +bs: S.Blocks(), +a: Pose, +b: Pose) -> Data:
  match n:
    case 0n:
      {a == b : Pose}
    case 1n+k:
      Hp.Ex(Pose, d => Gc.And(Gc.And(Hop(bs, Pose.call(a), Pose.call(d)), Gc.And(Stays(a, d), Gc.Alt({k == 0n : Nat}, {Takes(Pose.call(d)) == False{} : Bool}))), Gc.And({Ss.Call.is_good(Pose.call(d)) == True{} : Bool}, Blocks(k, bs, d, b))))

# the call d after n blocks gives no value to a frame, or its first step is the wrong one: behind a value for a frame a new pass begins
def Near.last(+n: Nat, +x: Ss.Fix, +d: Pose) -> Data:
  Gc.Alt({n == 0n : Nat}, Gc.Alt({Takes(Pose.call(d)) == False{} : Bool}, {Ss.Call.step(Ss.Fix.bs(x), Pose.call(d)) == Fl.Step.wrong{} : Fl.Step}))

# the block of a good call is wrong, and the lane comes to it from a by n blocks. Not only "a run of a is wrong": the run of a helper goes on in the frames of the owner, behind the value of its call beside, and there it may be wrong
def Near(+x: Ss.Fix, +a: Pose) -> Data:
  Hp.Ex(Nat, n => Hp.Ex(Pose, d => Gc.And(Blocks(n, Ss.Fix.bs(x), a, d), Gc.And(Near.last(n, x, d), Wn.Block(x, Pose.call(d))))))

# The next call
# -------------

# what a call of the state has besides: no scan is open there, its function has no mark, and what Block.law of ./lanes_block.bend asks of the program and of the call
def Ready(+g: N.Prog, +x: Ss.Fix, +c: Ss.Call, +v: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Nm.Fix.fine(x), Bl.Fix.lanes(x)), Gc.And(Tu.Fresh(g, c, v), {Ss.Call.is_good(c) == True{} : Bool}))

# as Tu.Stands, for some place, some words and some engine: the lane is at the call of a, with the machine z and the slice v
def Here(+g: N.Prog, +x: Ss.Fix, +l: Nat, a: Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells) -> Data:
  match a:
    case Pose{+c, +w, +m, +s, +zs}:
      Gc.And({S.Cells.mem(cs) == m : Bl.Words()}, Gc.And(Sy.Watch.holds(zs, S.Cells.mem(cs), S.Space.lay(s), Sy.Cells.shown(cs), S.Space.watch(s, 0n)), Gc.And(Ready(g, x, c, v), Hp.Ex(Bl.Where, p => Hp.Ex(Hp.Eng, e => Hp.Ex(Bl.Words(), ws => Hp.Ex(Ss.Go, o => Gc.And(Gc.And(N.Prog.calls(g, l, c, w, z, v, cs, s), Gc.And({w == N.Call.word(c, ws) : Nt.Wd}, Bl.Where.fine(p, zs))), Tu.Stands(g, x, l, c, z, v, cs, s, p, e, zs, ws, o)))))))))

# The lane is at the call of a: the machine z and the slice u. The memory of a is that of now. hs: the forks that it pushed since the call before, which all wait at this one, above k others. The places of others are as they were in cs
def At(+g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, a: Pose, +z: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), +k: Nat) -> Data:
  match a:
    case Pose{+d, +w, +m, +s, +zs}:
      Gc.And(Bl.Forks.at(hs, N.Prog.nums(g), d, m, w, k), Gc.And(N.Stay(N.Lane.others(l, N.Prog.layout(g), cs), m, S.Cells.mem(cs)), Here(g, x, l, Pose{d, w, m, s, zs}, z, u, S.Cells.with(cs, m))))

# k: how many frames the last call before the end of these n blocks left. What the last block pushed is above them
def Deep(n: Nat, +bs: S.Blocks(), +a: Pose, +k: Nat) -> Data:
  match n:
    case 0n:
      Unit
    case 1n+(+p):
      Hp.Ex(Pose, f => Gc.And(Blocks(p, bs, a, f), Gc.And(Gc.Alt({p == 0n : Nat}, {Takes(Pose.call(f)) == False{} : Bool}), {k == Bl.Len(Bl.Call.below(Pose.call(f))) : Nat})))

# after n blocks
def Next(+n: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +a: Pose, +cs: S.Cells, +d: Pose, +z: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs()) -> Data:
  Gc.And(Blocks(n, N.Prog.blocks(g), a, d), Hp.Ex(Nat, k => Gc.And(Deep(n, N.Prog.blocks(g), a, k), At(g, x, l, cs, d, z, u, hs, k))))

# the last of the steps as is a turn by a jump that is sure (b), or not
def Ended(as: Tr.Acts(), +b: Bool, +two: Nat, +z: S.Cpu, +v: Mm.Buffers) -> Data:
  match as:
    case Nil{}:
      Empty
    case Con{+a, Nil{}}:
      Tr.Jumps(b, two, z, v)
    case Con{+a, Con{+c, +r}}:
      Hp.Ex(S.Cpu, d => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), gs => Gc.And(Tr.Step(a, two, z, v, d, u, gs), Ended(Con{c, r}, b, two, d, u)))))

# the last of the steps as aims, when it is a jump that is sure (./lanes_aims.bend)
def Aimed(as: Tr.Acts(), +g: N.Prog, +z: S.Cpu, +v: Mm.Buffers) -> Data:
  match as:
    case Nil{}:
      Empty
    case Con{+a, Nil{}}:
      Ai.Aimed(g, z, v)
    case Con{+a, Con{+c, +r}}:
      Hp.Ex(S.Cpu, d => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), gs => Gc.And(Tr.Step(a, N.Prog.two(g), z, v, d, u, gs), Aimed(Con{c, r}, g, d, u)))))

# the last of the steps as, to the call d: to give a value to a frame it is a jump that is sure, and such a jump aims
def Last(+as: Tr.Acts(), +d: Pose, +g: N.Prog, +z: S.Cpu, +v: Mm.Buffers) -> Data:
  Gc.And(Gc.Alt(Ended(as, True{}, N.Prog.two(g), z, v), {Takes(Pose.call(d)) == False{} : Bool}), Aimed(as, g, z, v))

# A collection in the steps as went back to its function. It may have dropped some of the watched frames, so the lane begins a new walk there
def Return.at(a: Tr.Act, +g: N.Prog, +z: S.Cpu, +v: Mm.Buffers) -> Data:
  match a:
    case Tr.Act.turn{}:
      Hp.Ex(S.Cpu, d => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), gs => Gc.And(Tr.Step(Tr.Act.turn{}, N.Prog.two(g), z, v, d, u, gs), Gc.And({N.Enters(g, d) == True{} : Bool}, Tr.Backs(True{}, N.Prog.two(g), z, v))))))
    case _:
      Empty

def Returned(as: Tr.Acts(), +g: N.Prog, +z: S.Cpu, +v: Mm.Buffers) -> Data:
  match as:
    case Nil{}:
      Empty
    case Con{+a, rest}:
      Gc.Alt(Return.at(a, g, z, v), Hp.Ex(S.Cpu, d => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), gs => Gc.And(Tr.Step(a, N.Prog.two(g), z, v, d, u, gs), Returned(rest, g, d, u))))))

# some first steps bs of as came to the next call, by a turn. To give a value to a frame, this was a jump that is sure, and such a jump aims
def Arrived(+g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts()) -> Data:
  Hp.Ex(Tr.Acts(), bs => Hp.Ex(Tr.Acts(), r => Hp.Ex(Pose, d => Hp.Ex(S.Cpu, z2 => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), hs => Gc.And({as == Tr.Join(bs, r) : Tr.Acts()}, Gc.And({Tr.Ends.turn(bs) == True{} : Bool},
    Gc.And(Tr.Track(bs, N.Prog.two(g), z, v, z2, u, hs), Gc.And({N.Enters(g, z2) == True{} : Bool}, Gc.And(Last(bs, d, g, z, v), Next(1n, g, x, l, c, cs, d, z2, u, hs))))))))))))

# PREMISE: a lane at the call c made the steps as of the state, on which the host put what a host puts (On of ./lanes_hosted.bend), and one more turn, by which it comes to the start of a function
def First.law() -> Type:
  @+g: N.Prog -> @+x: Ss.Fix -> @+l: Nat -> @+c: Pose -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+cs: S.Cells -> @+as: Tr.Acts() -> @+zh: S.Cpu -> @+vh: Mm.Buffers -> @+hh: N.Halfs() -> @+z2: S.Cpu -> @+u: Mm.Buffers ->
    Here(g, x, l, c, z, v, cs) -> Ho.On(as, False{}, l, g, z, v, zh, vh, hh) -> Tr.Step(Tr.Act.turn{}, N.Prog.two(g), zh, vh, z2, u, Nil{}) -> Tr.Poor(l, N.Prog.two(g), zh, vh) -> {N.Enters(g, z2) == True{} : Bool} ->
      Gc.Alt(Near(x, c), Gc.Alt(Returned(Tr.Join(as, [Tr.Act.turn{}]), g, z, v), Arrived(g, x, l, c, z, v, cs, Tr.Join(as, [Tr.Act.turn{}]))))

# a function can be used once, and the walk may go through more calls than one
def Firsts(k: Nat) -> Type:
  match k:
    case 0n:
      Unit
    case 1n+p:
      First.law() & Firsts(p)

# a run of c is wrong: M.Right says that this is not so (never of ./lanes_jump_proof.bend). Or the lane is at the next call
# zh, vh: before its last turn. This turn aims
def Meets(+g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Pose, +cs: S.Cells, +zh: S.Cpu, +vh: Mm.Buffers, +z2: S.Cpu, +u: Mm.Buffers, +hh: N.Halfs()) -> Data:
  Gc.Alt(Near(x, c), Gc.And(Ai.Aimed(g, zh, vh), Hp.Ex(Nat, n => Hp.Ex(Pose, e => Next(1n+n, g, x, l, c, cs, e, z2, u, hh)))))

# LAW. zh, vh, hh: where the lane is by the state, j steps after c, and the forks that it pushed since. One more turn comes to the start of a function
def Meets.law() -> Type:
  @+g: N.Prog -> @+x: Ss.Fix -> @+l: Nat -> @+c: Pose -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+cs: S.Cells -> @+j: Nat -> @+zh: S.Cpu -> @+vh: Mm.Buffers -> @+last: Bool -> @+hh: N.Halfs() ->
    @+u: Mm.Buffers -> @+z2: S.Cpu -> Here(g, x, l, c, z, v, cs) -> N.Since(j, l, g, z, v, zh, vh, last, hh) -> Tr.Step(Tr.Act.turn{}, N.Prog.two(g), zh, vh, z2, u, Nil{}) -> {N.Enters(g, z2) == True{} : Bool} -> Tr.Backs(False{}, N.Prog.two(g), zh, vh) -> Tr.Poor(l, N.Prog.two(g), zh, vh) -> Meets(g, x, l, c, cs, zh, vh, z2, u, hh)

# Lists
# -----

def T() -> Tr.Act:
  Tr.Act.turn{}

# the last act of as is that of bs and r: it is the end of bs, or of r
def Snoc(+as: Tr.Acts(), +bs: Tr.Acts(), +r: Tr.Acts()) -> Data:
  Gc.Alt(Gc.And({r == Nil{} : Tr.Acts()}, {bs == Tr.Join(as, [T()]) : Tr.Acts()}), Hp.Ex(Tr.Acts(), q => Gc.And({r == Tr.Join(q, [T()]) : Tr.Acts()}, {as == Tr.Join(bs, q) : Tr.Acts()})))

def Tail(as: Tr.Acts()) -> Tr.Acts():
  match as:
    case Nil{}:
      Nil{}
    case Con{_, r}:
      r

def Head(as: Tr.Acts()) -> Tr.Act:
  match as:
    case Nil{}:
      T()
    case Con{a, _}:
      a

def Is.nil(as: Tr.Acts()) -> Bool:
  match as:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

def join.nil(as: Tr.Acts()) -> {Tr.Join(as, Nil{}) == as : Tr.Acts()}:
  match as:
    case Nil{}:
      {==}
    case Con{+a, +r}:
      %Equal.sym(Tr.Acts(), Tr.Join(r, Nil{}), r, join.nil(r)) : {Con{a, _} == Con{a, r} : Tr.Acts()}
      {==}

def snoc.con(+a: Tr.Act, +b: Tr.Act, +as: Tr.Acts(), +bs: Tr.Acts(), +r: Tr.Acts(), +e: {a == b : Tr.Act}, h: Snoc(as, bs, r)) -> Snoc(Con{a, as}, Con{b, bs}, r):
  match h:
    case Inl{Tuple{x, +y}}:
      Inl{(x, (%e : {Con{_, bs} == Con{a, Tr.Join(as, [T()])} : Tr.Acts()}; (%Equal.sym(Tr.Acts(), bs, Tr.Join(as, [T()]), y) : {Con{a, _} == Con{a, Tr.Join(as, [T()])} : Tr.Acts()}; {==})))}
    case Inr{Tuple{+q, Tuple{x, +y}}}:
      Inr{(q, (x, (%e : {Con{a, as} == Con{_, Tr.Join(bs, q)} : Tr.Acts()}; (%y : {Con{a, as} == Con{a, _} : Tr.Acts()}; {==}))))}

def snoc.one(+b: Tr.Act, rest: Tr.Acts(), r: Tr.Acts(), +e: {[T()] == Con{b, Tr.Join(rest, r)} : Tr.Acts()}) -> Snoc(Nil{}, Con{b, rest}, r):
  match rest r:
    case Nil{} Nil{}:
      Inl{({==}, Equal.sym(Tr.Acts(), [T()], [b], e))}
    case Nil{} Con{+y, +q}:
      K.ft(Snoc(Nil{}, [b], Con{y, q}), Equal.cong(Tr.Acts(), Bool, l => Is.nil(Tail(l)), [T()], Con{b, Con{y, q}}, e))
    case Con{+y, +q} +r:
      K.ft(Snoc(Nil{}, Con{b, Con{y, q}}, r), Equal.cong(Tr.Acts(), Bool, l => Is.nil(Tail(l)), [T()], Con{b, Con{y, Tr.Join(q, r)}}, e))

def snoc(as: Tr.Acts(), bs: Tr.Acts(), +r: Tr.Acts(), +e: {Tr.Join(as, [T()]) == Tr.Join(bs, r) : Tr.Acts()}) -> Snoc(as, bs, r):
  match as bs:
    case +as Nil{}:
      Inr{(as, (Equal.sym(Tr.Acts(), Tr.Join(as, [T()]), r, e), {==}))}
    case Nil{} Con{+b, +rest}:
      snoc.one(b, rest, r, e)
    case Con{+a, +q} Con{+b, +rest}:
      snoc.con(a, b, q, rest, r, Equal.cong(Tr.Acts(), Tr.Act, l => Head(l), Con{a, Tr.Join(q, [T()])}, Con{b, Tr.Join(rest, r)}, e), snoc(q, rest, r, Equal.cong(Tr.Acts(), Tr.Acts(), l => Tail(l), Con{a, Tr.Join(q, [T()])}, Con{b, Tr.Join(rest, r)}, e)))

def Len(as: Tr.Acts()) -> Nat:
  match as:
    case Nil{}:
      0n
    case Con{_, r}:
      1n+Len(r)

# what comes after bs is no longer than all
def less(bs: Tr.Acts(), +q: Tr.Acts(), n: Nat, +h: Gc.Le(1n+Len(Tr.Join(bs, q)), n)) -> Gc.Le(1n+Len(q), n):
  match bs n:
    case Nil{} _:
      h
    case Con{+a, +r} 0n:
      K.ff(Gc.Le(1n+Len(q), 0n), h)
    case Con{+a, +r} 1n+(+p):
      K.le.trans(1n+Len(q), p, 1n+p, less(r, q, p, h), K.le.right(1n, p))

def shorter(bs: Tr.Acts(), +q: Tr.Acts(), +p: Nat, +l: {Tr.Ends.turn(bs) == True{} : Bool}, +h: Gc.Le(1n+Len(Tr.Join(bs, q)), 1n+p)) -> Gc.Le(1n+Len(q), p):
  match bs:
    case Nil{}:
      K.ff(Gc.Le(1n+Len(q), p), l)
    case Con{_, +r}:
      less(r, q, p, h)

# one more turn with no fork
def track.snoc(as: Tr.Acts(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), +d2: S.Cpu, +u: Mm.Buffers, h: Tr.Track(as, two, d, v, d1, w, hs), +s: Tr.Step(T(), two, d1, w, d2, u, Nil{})) -> Tr.Track(Tr.Join(as, [T()]), two, d, v, d2, u, hs):
  match as h:
    case Nil{} Tuple{+a, Tuple{+b, +c}}:
      %Equal.sym(N.Halfs(), hs, Nil{}, c) : Tr.Track([T()], two, d, v, d2, u, _)
      (d2, (u, (Nil{}, (Nil{}, ((%a : Tr.Step(T(), two, _, v, d2, u, Nil{}); (%b : Tr.Step(T(), two, d1, _, d2, u, Nil{}); s)), ({==}, ({==}, ({==}, {==}))))))))
    case Con{+a, +r} Tuple{+e, Tuple{+y, Tuple{+gs, Tuple{+ks, Tuple{t, Tuple{q, i}}}}}}:
      (e, (y, (gs, (ks, (t, (q, track.snoc(r, two, e, y, d1, w, ks, d2, u, i, s)))))))

# From one call to the next
# -------------------------

def stay.trans(ps: List<&2, Gc.Spot>, +m: Bl.Words(), +n: Bl.Words(), +k: Bl.Words(), h: N.Stay(ps, m, n), g: N.Stay(ps, n, k)) -> N.Stay(ps, m, k):
  match ps h g:
    case Nil{} _ _:
      Unit{}
    case Con{Gc.Spot{+a, +i}, +r} Tuple{x, xs} Tuple{y, ys}:
      (Equal.trans(Bl.Words(), Hp.Mem.words(i, m, a), Hp.Mem.words(i, n, a), Hp.Mem.words(i, k, a), x, y), stay.trans(r, m, n, k, xs, ys))

def stay.refl(ps: List<&2, Gc.Spot>, +m: Bl.Words()) -> N.Stay(ps, m, m):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Gc.Spot{+a, +i}, +r}:
      ({==}, stay.refl(r, m))

def with.mem(cs: S.Cells) -> {S.Cells.with(cs, S.Cells.mem(cs)) == cs : S.Cells}:
  match cs:
    case S.Cells{_, _, _, _}:
      {==}

# what is so of a lane that came to e since d, whose memory was m, is so since c
def at.lift(+g: N.Prog, +x: Ss.Fix, +l: Nat, cs: S.Cells, +m: Bl.Words(), e: Pose, +z: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), +k: Nat, st: N.Stay(N.Lane.others(l, N.Prog.layout(g), cs), m, S.Cells.mem(cs)), h: At(g, x, l, S.Cells.with(cs, m), e, z, u, hs, k)) -> At(g, x, l, cs, e, z, u, hs, k):
  match cs e h:
    case S.Cells{+m0, +shown, +notes, +ss} Pose{+d, +w, +m2, +s, +zs} Tuple{a, Tuple{b, c}}:
      (a, (stay.trans(N.Lane.others(l, N.Prog.layout(g), S.Cells{m0, shown, notes, ss}), m2, m, m0, b, st), c))

def with.with(cs: S.Cells, +m: Bl.Words(), +m2: Bl.Words()) -> {S.Cells.with(S.Cells.with(cs, m), m2) == S.Cells.with(cs, m2) : S.Cells}:
  match cs:
    case S.Cells{_, _, _, _}:
      {==}

def blocks.con(+n: Nat, +bs: S.Blocks(), +c: Pose, +d: Pose, +e: Pose, +t: {Takes(Pose.call(d)) == False{} : Bool}, h: Blocks(1n, bs, c, d), k: Blocks(n, bs, d, e)) -> Blocks(1n+n, bs, c, e):
  match h:
    case Tuple{+f, Tuple{Tuple{a, Tuple{s, _}}, Tuple{b, +q}}}:
      (f, ((a, (s, Inr{(%Equal.sym(Pose, f, d, q) : {Takes(Pose.call(_)) == False{} : Bool}; t)})), (b, (%Equal.sym(Pose, f, d, q) : Blocks(n, bs, _, e); k))))

def deep.con(+n: Nat, +bs: S.Blocks(), +c: Pose, +d: Pose, +k: Nat, +t: {Takes(Pose.call(d)) == False{} : Bool}, h: Blocks(1n, bs, c, d), q: Deep(1n+n, bs, d, k)) -> Deep(1n+(1n+n), bs, c, k):
  match q:
    case Tuple{+f, Tuple{+b, Tuple{Inl{+e}, j}}}:
      (f, (blocks.con(n, bs, c, d, f, t, h, b), (Inr{(+b0 = {(%e : Blocks(_, bs, d, f); b) : Blocks(0n, bs, d, f)}; %b0 : {Takes(Pose.call(_)) == False{} : Bool}; t)}, j)))
    case Tuple{+f, Tuple{+b, Tuple{Inr{+e}, j}}}:
      (f, (blocks.con(n, bs, c, d, f, t, h, b), (Inr{e}, j)))

def near.more(n: Nat, +x: Ss.Fix, +d: Pose, +e: Pose, b: Blocks(n, Ss.Fix.bs(x), d, e), no: {Takes(Pose.call(d)) == False{} : Bool}, t: Near.last(n, x, e)) -> Gc.Alt({Takes(Pose.call(e)) == False{} : Bool}, {Ss.Call.step(Ss.Fix.bs(x), Pose.call(e)) == Fl.Step.wrong{} : Fl.Step}):
  match n b t:
    case 0n q _:
      Inl{(%q : {Takes(Pose.call(_)) == False{} : Bool}; no)}
    case 1n+(+m) _ Inl{z}:
      K.ft(Gc.Alt({Takes(Pose.call(e)) == False{} : Bool}, {Ss.Call.step(Ss.Fix.bs(x), Pose.call(e)) == Fl.Step.wrong{} : Fl.Step}), Equal.cong(Nat, Bool, y => Nat.is_eq(y, 0n), 0n, 1n+m, Equal.sym(Nat, 1n+m, 0n, z)))
    case 1n+_ _ Inr{g}:
      g

def near.lift(+x: Ss.Fix, +c: Pose, +d: Pose, +no: {Takes(Pose.call(d)) == False{} : Bool}, +h: Blocks(1n, Ss.Fix.bs(x), c, d), w: Near(x, d)) -> Near(x, c):
  match w:
    case Tuple{+n, Tuple{+e, Tuple{+b, Tuple{+t, +r}}}}:
      (1n+n, (e, (blocks.con(n, Ss.Fix.bs(x), c, d, e, no, h, b), (Inr{near.more(n, x, d, e, b, no, t)}, r))))

# the next call is the wrong one
def near.one(+x: Ss.Fix, +bs: S.Blocks(), +c: Pose, +d: Pose, +e: {bs == Ss.Fix.bs(x) : S.Blocks()}, +h: Blocks(1n, bs, c, d), +w: {Ss.Call.step(bs, Pose.call(d)) == Fl.Step.wrong{} : Fl.Step}) -> Near(x, c):
  +w2 = {(%e : {Ss.Call.step(_, Pose.call(d)) == Fl.Step.wrong{} : Fl.Step}; w) : {Ss.Call.step(Ss.Fix.bs(x), Pose.call(d)) == Fl.Step.wrong{} : Fl.Step}}
  (1n, (d, ((%e : Blocks(1n, _, c, d); h), (Inr{Inr{w2}}, Inl{w2}))))

def Way(+n: Nat, +bs: S.Blocks(), +c: Pose, +d: Pose) -> Data:
  Gc.And(Blocks(n, bs, c, d), Gc.Alt({n == 0n : Nat}, {Takes(Pose.call(d)) == False{} : Bool}))

def takes.of(k: Nat, +bs: S.Blocks(), +f: Pose, +d: Pose, a: Gc.Alt({k == 0n : Nat}, {Takes(Pose.call(f)) == False{} : Bool}), r: Blocks(k, bs, f, d), t: {Takes(Pose.call(d)) == False{} : Bool}) -> {Takes(Pose.call(f)) == False{} : Bool}:
  match k a r:
    case 0n _ e:
      %Equal.sym(Pose, f, d, e) : {Takes(Pose.call(_)) == False{} : Bool}
      t
    case 1n+(+m) Inl{z} _:
      K.ft({Takes(Pose.call(f)) == False{} : Bool}, Equal.cong(Nat, Bool, x => Nat.is_eq(x, 0n), 0n, 1n+m, Equal.sym(Nat, 1n+m, 0n, z)))
    case 1n+(+m) Inr{q} _:
      q

def takes.last(+n: Nat, +d: Pose, t: Gc.Alt({1n+n == 0n : Nat}, {Takes(Pose.call(d)) == False{} : Bool})) -> {Takes(Pose.call(d)) == False{} : Bool}:
  match t:
    case Inl{z}:
      K.ft({Takes(Pose.call(d)) == False{} : Bool}, Equal.cong(Nat, Bool, x => Nat.is_eq(x, 0n), 0n, 1n+n, Equal.sym(Nat, 1n+n, 0n, z)))
    case Inr{q}:
      q

def near.way(n: Nat, +x: Ss.Fix, +c: Pose, +d: Pose, h: Blocks(n, Ss.Fix.bs(x), c, d), t: Gc.Alt({n == 0n : Nat}, {Takes(Pose.call(d)) == False{} : Bool}), w: Near(x, d)) -> Near(x, c):
  match n h t:
    case 0n e _:
      %Equal.sym(Pose, c, d, e) : Near(x, _)
      w
    case 1n+(+k) Tuple{+f, Tuple{Tuple{+p, Tuple{+s, +a}}, Tuple{+q, +r}}} t:
      +no = {takes.last(k, d, t) : {Takes(Pose.call(d)) == False{} : Bool}}
      near.lift(x, c, f, takes.of(k, Ss.Fix.bs(x), f, d, a, r, no), (f, ((p, (s, Inl{{==}})), (q, {==}))), near.way(k, x, f, d, r, Inr{no}, w))

def wrong.lift(+x: Ss.Fix, +c: Pose, +d: Pose, h: Blocks(1n, Ss.Fix.bs(x), c, d), w: Ss.Ends.wrong(x, Ss.Call.step(Ss.Fix.bs(x), Pose.call(d)))) -> Ss.Ends.wrong(x, Ss.Call.step(Ss.Fix.bs(x), Pose.call(c))):
  match h w:
    case Tuple{+f, Tuple{Tuple{Inl{Tuple{+i, Tuple{+u, Tuple{Tuple{Tuple{Tuple{+p0, _}, _}, Tuple{+s, _}}, _}}}}, _}, Tuple{_, +q}}} Tuple{+k, +r}:
      +bs = Ss.Fix.bs(x)
      (Nat.add(i, 1n+k), Equal.trans(Fl.Step, Fl.State.run(Nat.add(i, 1n+k), bs, Ss.Call.step(bs, Pose.call(c))), Fl.State.run(k, bs, Ss.Call.step(bs, Pose.call(f))), Fl.Step.wrong{}, Rf.run.on(i, k, bs, Ss.Call.step(bs, Pose.call(c)), u, Ss.Call.step(bs, Pose.call(f)), p0, s),
        (%Equal.sym(Pose, f, d, q) : {Fl.State.run(k, bs, Ss.Call.step(bs, Pose.call(_))) == Fl.Step.wrong{} : Fl.Step}; r)))
    case Tuple{+f, Tuple{Tuple{Inr{Tuple{+s, _}}, _}, Tuple{_, +q}}} Tuple{+k, +r}:
      +bs = Ss.Fix.bs(x)
      (k, (%Equal.sym(Fl.Step, Ss.Call.step(bs, Pose.call(c)), Ss.Call.step(bs, Pose.call(f)), s) : {Fl.State.run(k, bs, _) == Fl.Step.wrong{} : Fl.Step}; (%Equal.sym(Pose, f, d, q) : {Fl.State.run(k, bs, Ss.Call.step(bs, Pose.call(_))) == Fl.Step.wrong{} : Fl.Step}; r)))

def ends.way(n: Nat, +x: Ss.Fix, +c: Pose, +d: Pose, h: Blocks(n, Ss.Fix.bs(x), c, d), w: Ss.Ends.wrong(x, Ss.Call.step(Ss.Fix.bs(x), Pose.call(d)))) -> Ss.Ends.wrong(x, Ss.Call.step(Ss.Fix.bs(x), Pose.call(c))):
  match n h:
    case 0n e:
      %Equal.sym(Pose, c, d, e) : Ss.Ends.wrong(x, Ss.Call.step(Ss.Fix.bs(x), Pose.call(_)))
      w
    case 1n+(+k) Tuple{+f, Tuple{Tuple{+p, Tuple{+s, _}}, Tuple{+q, +r}}}:
      wrong.lift(x, c, f, (f, ((p, (s, Inl{{==}})), (q, {==}))), ends.way(k, x, f, d, r, w))

# the run of c is wrong: what a lane without a hole in its frames asks (V.Never)
def near.ends(+x: Ss.Fix, +c: Pose, w: Near(x, c)) -> Ss.Ends.wrong(x, Ss.Call.step(Ss.Fix.bs(x), Pose.call(c))):
  match w:
    case Tuple{+n, Tuple{+d, Tuple{+b, Tuple{_, +r}}}}:
      ends.way(n, x, c, d, b, Wn.block.ends(x, Pose.call(d), r))

def same.blocks(+g: N.Prog, +x: Ss.Fix, +l: Nat, c: Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, h: Here(g, x, l, c, z, v, cs)) -> {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}:
  match c h:
    case Pose{_, _, _, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{e, _}}}}}}}}}}:
      e

def lift(+g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Pose, +cs: S.Cells, +d: Pose, +m: Bl.Words(), +zh: S.Cpu, +vh: Mm.Buffers, +z2: S.Cpu, +u: Mm.Buffers, +hh: N.Halfs(), +e: {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}, +no: {Takes(Pose.call(d)) == False{} : Bool}, +b: Blocks(1n, N.Prog.blocks(g), c, d), +st: N.Stay(N.Lane.others(l, N.Prog.layout(g), cs), m, S.Cells.mem(cs)), h: Meets(g, x, l, d, S.Cells.with(cs, m), zh, vh, z2, u, hh)) -> Meets(g, x, l, c, cs, zh, vh, z2, u, hh):
  match h:
    case Inl{w}:
      Inl{near.lift(x, c, d, no, (%e : Blocks(1n, _, c, d); b), w)}
    case Inr{Tuple{ai, Tuple{+n, Tuple{+f, Tuple{k, Tuple{+i, Tuple{q, a}}}}}}}:
      Inr{(ai, (1n+n, (f, (blocks.con(1n+n, N.Prog.blocks(g), c, d, f, no, b, k), (i, (deep.con(n, N.Prog.blocks(g), c, d, i, no, b, q), at.lift(g, x, l, cs, m, f, z2, u, hh, i, st, a)))))))}

# The walk
# --------

# the whole way is the one to the next call
def whole(+g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Pose, +cs: S.Cells, +d: Pose, +zb: S.Cpu, +ub: Mm.Buffers, +hb: N.Halfs(), +zh: S.Cpu, +vh: Mm.Buffers, +z2: S.Cpu, +u: Mm.Buffers, +hh: N.Halfs(), ai: Ai.Aimed(g, zh, vh), o: Tr.One(zb, ub, hb, z2, u, hh), nx: Next(1n, g, x, l, c, cs, d, zb, ub, hb)) -> Meets(g, x, l, c, cs, zh, vh, z2, u, hh):
  match ai o:
    case ai Tuple{+a, Tuple{+b, +e}}:
      Inr{(ai, (0n, (d, (%a : Next(1n, g, x, l, c, cs, d, _, u, hh); (%b : Next(1n, g, x, l, c, cs, d, zb, _, hh); (%e : Next(1n, g, x, l, c, cs, d, zb, ub, _); nx))))))}

# where the way was cut, the lane had no fork
def Rest(+q: Tr.Acts(), +g: N.Prog, +zb: S.Cpu, +ub: Mm.Buffers, +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs()) -> Data:
  Tr.On(q, g, zb, ub, zh, vh, hh)

def rest.of(+q: Tr.Acts(), +g: N.Prog, +d1: S.Cpu, +u1: Mm.Buffers, +ps: N.Halfs(), +qs: N.Halfs(), +zb: S.Cpu, +ub: Mm.Buffers, +hb: N.Halfs(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +en: {N.Enters(g, zb) == True{} : Bool}, on: Tr.On(q, g, d1, u1, zh, vh, qs), +e: {hh == Tr.Cat(ps, qs) : N.Halfs()}, o: Tr.One(d1, u1, ps, zb, ub, hb),
  k: Gc.Alt({ps == Nil{} : N.Halfs()}, {N.Enters(g, d1) == False{} : Bool})) -> Rest(q, g, zb, ub, zh, vh, hh):
  match o k:
    case Tuple{+a, Tuple{+b, _}} Inl{+n}:
      %Equal.sym(N.Halfs(), hh, qs, Equal.trans(N.Halfs(), hh, Tr.Cat(ps, qs), qs, e, (%Equal.sym(N.Halfs(), ps, Nil{}, n) : {Tr.Cat(_, qs) == qs : N.Halfs()}; {==}))) : Tr.On(q, g, zb, ub, zh, vh, _)
      %a : Tr.On(q, g, _, ub, zh, vh, qs)
      %b : Tr.On(q, g, d1, _, zh, vh, qs)
      on
    case Tuple{+a, _} Inr{+n}:
      K.ft(Rest(q, g, zb, ub, zh, vh, hh), Equal.trans(Bool, True{}, N.Enters(g, zb), False{}, Equal.sym(Bool, N.Enters(g, zb), True{}, en), (%a : {N.Enters(g, _) == False{} : Bool}; n)))

def cut(+bs: Tr.Acts(), +q: Tr.Acts(), +g: N.Prog, +z: S.Cpu, +v: Mm.Buffers, +zb: S.Cpu, +ub: Mm.Buffers, +hb: N.Halfs(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +en: {N.Enters(g, zb) == True{} : Bool}, tr: Tr.Track(bs, N.Prog.two(g), z, v, zb, ub, hb), h: Tr.Cut.on(bs, q, g, z, v, zh, vh, hh)) -> Rest(q, g, zb, ub, zh, vh, hh):
  match h:
    case Tuple{+d1, Tuple{+u1, Tuple{+ps, Tuple{+qs, Tuple{t, Tuple{on, Tuple{+e, k}}}}}}}:
      rest.of(q, g, d1, u1, ps, qs, zb, ub, hb, zh, vh, hh, en, on, e, Tr.same(bs, N.Prog.two(g), z, v, d1, u1, ps, zb, ub, hb, t, tr), k)

def Loop(+p: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +u: Mm.Buffers, +z2: S.Cpu) -> Type:
  @+c: Pose -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+cs: S.Cells -> @+as: Tr.Acts() -> Gc.Le(1n+Len(as), p) -> Here(g, x, l, c, z, v, cs) -> Ho.On(as, False{}, l, g, z, v, zh, vh, hh) -> Meets(g, x, l, c, cs, zh, vh, z2, u, hh)

# One turn more or not
# --------------------

def ended.at(+as: Tr.Acts(), +two: Nat, +d: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), +d2: S.Cpu, +u2: Mm.Buffers, +gs2: N.Halfs(), o: Tr.One(d, u, gs, d2, u2, gs2), h: Ended(as, True{}, two, d, u)) -> Ended(as, True{}, two, d2, u2):
  match o:
    case Tuple{+a, Tuple{+b, _}}:
      %a : Ended(as, True{}, two, _, u2)
      %b : Ended(as, True{}, two, d, _)
      h

def ended.not(as: Tr.Acts(), -X: Type, +two: Nat, +z: S.Cpu, +v: Mm.Buffers, h: Ended(as, True{}, two, z, v), k: Ended(as, False{}, two, z, v)) -> X:
  match as h k:
    case Nil{} h _:
      Empty.absurd(X, h)
    case Con{+a, Nil{}} h k:
      Tr.jumps.not(X, two, z, v, h, k)
    case Con{+a, Con{+c, +r}} Tuple{+d, Tuple{+u, Tuple{+gs, Tuple{s, h}}}} Tuple{+d2, Tuple{+u2, Tuple{+gs2, Tuple{s2, k}}}}:
      ended.not(Con{c, r}, X, two, d2, u2, ended.at(Con{c, r}, two, d, u, gs, d2, u2, gs2, Tr.step.one(a, two, z, v, d, u, gs, d2, u2, gs2, s, s2), h), k)

# where the steps bs of a way end
def Calmed(+bs: Tr.Acts(), +g: N.Prog, +z: S.Cpu, +v: Mm.Buffers) -> Data:
  Hp.Ex(S.Cpu, d => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), ps => Gc.And(Tr.Track(bs, N.Prog.two(g), z, v, d, u, ps), Gc.Alt({N.Enters(g, d) == False{} : Bool}, Ended(bs, False{}, N.Prog.two(g), z, v))))))

def calm.more(+a: Tr.Act, +c: Tr.Act, +q: Tr.Acts(), +g: N.Prog, +z: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u1: Mm.Buffers, +gs: N.Halfs(), +s: Tr.Step(a, N.Prog.two(g), z, v, d1, u1, gs), h: Calmed(Con{c, q}, g, d1, u1)) -> Calmed(Con{a, Con{c, q}}, g, z, v):
  match h:
    case Tuple{+d, Tuple{+u, Tuple{+ps, Tuple{t, Inl{o}}}}}:
      (d, (u, (Tr.Cat(gs, ps), ((d1, (u1, (gs, (ps, (s, ({==}, t)))))), Inl{o}))))
    case Tuple{+d, Tuple{+u, Tuple{+ps, Tuple{t, Inr{o}}}}}:
      (d, (u, (Tr.Cat(gs, ps), ((d1, (u1, (gs, (ps, (s, ({==}, t)))))), Inr{(d1, (u1, (gs, (s, o))))}))))

def calm.one(+g: N.Prog, +r: Tr.Acts(), +z: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), h: Tr.On(Con{T(), r}, g, z, v, d2, w, hs)) -> Calmed([T()], g, z, v):
  match h:
    case Inl{Tuple{+d1, Tuple{+u, Tuple{+gs, Tuple{+ks, Tuple{Tuple{s, o}, _}}}}}}:
      (d1, (u, (Tr.Cat(gs, Nil{}), ((d1, (u, (gs, (Nil{}, (s, ({==}, ({==}, ({==}, {==})))))))), Inl{Tr.rests.in(g, d1, u, o)}))))
    case Inr{Tuple{+d1, Tuple{+u, Tuple{Tuple{s, Inl{o}}, _}}}}:
      (d1, (u, (Nil{}, ((d1, (u, (Nil{}, (Nil{}, (s, ({==}, ({==}, ({==}, {==})))))))), Inl{Tr.rests.in(g, d1, u, o)}))))
    case Inr{Tuple{+d1, Tuple{+u, Tuple{Tuple{s, Inr{Tuple{_, Tuple{o, _}}}}, _}}}}:
      (d1, (u, (Nil{}, ((d1, (u, (Nil{}, (Nil{}, (s, ({==}, ({==}, ({==}, {==})))))))), Inr{o}))))

def ends.rest(a: Tr.Act, +c: Tr.Act, +q: Tr.Acts(), e: {Tr.Ends.turn(Con{a, Con{c, q}}) == True{} : Bool}) -> {Tr.Ends.turn(Con{c, q}) == True{} : Bool}:
  match a e:
    case Tr.Act.turn{} e:
      e
    case Tr.Act.bulk{_, _} e:
      e
    case Tr.Act.host{_} e:
      e

# LEMMA
def calmed(bs: Tr.Acts(), +r: Tr.Acts(), +g: N.Prog, +z: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), e: {Tr.Ends.turn(bs) == True{} : Bool}, h: Tr.On(Tr.Join(bs, r), g, z, v, d2, w, hs)) -> Calmed(bs, g, z, v):
  match bs e h:
    case Nil{} e _:
      K.ff(Calmed(Nil{}, g, z, v), e)
    case Con{Tr.Act.turn{}, Nil{}} _ h:
      calm.one(g, r, z, v, d2, w, hs, h)
    case Con{Tr.Act.bulk{+x, +y}, Nil{}} e _:
      K.ff(Calmed([Tr.Act.bulk{x, y}], g, z, v), e)
    case Con{Tr.Act.host{+x}, Nil{}} e _:
      K.ff(Calmed([Tr.Act.host{x}], g, z, v), e)
    case Con{+a, Con{+c, +q}} e Inl{Tuple{+d1, Tuple{+u, Tuple{+gs, Tuple{+ks, Tuple{Tuple{+s, _}, Tuple{_, i}}}}}}}:
      calm.more(a, c, q, g, z, v, d1, u, gs, s, calmed(Con{c, q}, r, g, d1, u, d2, w, ks, ends.rest(a, c, q, e), Tr.in.on(Tr.Join(Con{c, q}, r), g, d1, u, d2, w, ks, i)))
    case Con{+a, Con{+c, +q}} e Inr{Tuple{+d1, Tuple{+u, Tuple{Tuple{+s, _}, o}}}}:
      calm.more(a, c, q, g, z, v, d1, u, Nil{}, s, calmed(Con{c, q}, r, g, d1, u, d2, w, hs, ends.rest(a, c, q, e), o))

def one.cpu(+d: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), +d2: S.Cpu, +w: Mm.Buffers, +ks: N.Halfs(), h: Tr.One(d, u, hs, d2, w, ks)) -> {d == d2 : S.Cpu}:
  match h:
    case Tuple{a, _}:
      a

def clash(-X: Type, +g: N.Prog, +d: S.Cpu, +zb: S.Cpu, +a: {d == zb : S.Cpu}, +en: {N.Enters(g, zb) == True{} : Bool}, +o: {N.Enters(g, d) == False{} : Bool}) -> X:
  K.ft(X, Equal.trans(Bool, True{}, N.Enters(g, zb), False{}, Equal.sym(Bool, N.Enters(g, zb), True{}, en), (%a : {N.Enters(g, _) == False{} : Bool}; o)))

# the call at which the way goes on got no value for a frame
def free.of(+bs: Tr.Acts(), +g: N.Prog, +z: S.Cpu, +v: Mm.Buffers, +zb: S.Cpu, +ub: Mm.Buffers, +hb: N.Halfs(), +t: Bool, +tr: Tr.Track(bs, N.Prog.two(g), z, v, zb, ub, hb), +en: {N.Enters(g, zb) == True{} : Bool}, h: Gc.Alt(Ended(bs, True{}, N.Prog.two(g), z, v), {t == False{} : Bool}), c: Calmed(bs, g, z, v)) -> {t == False{} : Bool}:
  match h c:
    case Inr{e} _:
      e
    case Inl{y} Tuple{+d, Tuple{+u, Tuple{+ps, Tuple{_, Inr{k}}}}}:
      ended.not(bs, {t == False{} : Bool}, N.Prog.two(g), z, v, y, k)
    case Inl{_} Tuple{+d, Tuple{+u, Tuple{+ps, Tuple{q, Inl{o}}}}}:
      clash({t == False{} : Bool}, g, d, zb, one.cpu(d, u, ps, zb, ub, hb, Tr.same(bs, N.Prog.two(g), z, v, d, u, ps, zb, ub, hb, q, tr)), en, o)

# No return of a collection
# -------------------------

def back.turn(-X: Type, +g: N.Prog, +z: S.Cpu, +v: Mm.Buffers, +d: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), +d1: S.Cpu, +u1: Mm.Buffers, +gs1: N.Halfs(), +s: Tr.Step(T(), N.Prog.two(g), z, v, d, u, gs), +s1: Tr.Step(T(), N.Prog.two(g), z, v, d1, u1, gs1), +en: {N.Enters(g, d) == True{} : Bool}, +b: Tr.Backs(True{}, N.Prog.two(g), z, v), h: Tr.Calm(T(), g, z, v, d1, u1)) -> X:
  match h:
    case Inl{o}:
      clash(X, g, d1, d, one.cpu(d1, u1, gs1, d, u, gs, Tr.step.one(T(), N.Prog.two(g), z, v, d1, u1, gs1, d, u, gs, s1, s)), en, Tr.rests.in(g, d1, u1, o))
    case Inr{Tuple{_, Tuple{_, k}}}:
      Tr.backs.not(X, N.Prog.two(g), z, v, b, k)

def back.at(a: Tr.Act, -X: Type, +g: N.Prog, +z: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u1: Mm.Buffers, +gs1: N.Halfs(), +s1: Tr.Step(a, N.Prog.two(g), z, v, d1, u1, gs1), h: Return.at(a, g, z, v), k: Tr.Calm(a, g, z, v, d1, u1)) -> X:
  match a s1 h k:
    case Tr.Act.turn{} +s1 Tuple{+d, Tuple{+u, Tuple{+gs, Tuple{+s, Tuple{+en, +b}}}}} k:
      back.turn(X, g, z, v, d, u, gs, d1, u1, gs1, s, s1, en, b, k)
    case Tr.Act.bulk{_, _} _ h _:
      Empty.absurd(X, h)
    case Tr.Act.host{_} _ h _:
      Empty.absurd(X, h)

def out.calm(a: Tr.Act, +g: N.Prog, +z: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, h: Tr.Out(a, g, d1, u)) -> Tr.Calm(a, g, z, v, d1, u):
  match a h:
    case Tr.Act.turn{} h:
      Inl{h}
    case Tr.Act.bulk{_, _} _:
      Unit{}
    case Tr.Act.host{_} _:
      Unit{}

def returned.at(+as: Tr.Acts(), +g: N.Prog, +d: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), +d2: S.Cpu, +u2: Mm.Buffers, +gs2: N.Halfs(), o: Tr.One(d, u, gs, d2, u2, gs2), h: Returned(as, g, d, u)) -> Returned(as, g, d2, u2):
  match o:
    case Tuple{+a, Tuple{+b, _}}:
      %a : Returned(as, g, _, u2)
      %b : Returned(as, g, d, _)
      h

def returned.last(-X: Type, +g: N.Prog, +z: S.Cpu, +v: Mm.Buffers, +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), on: Tr.In(Nil{}, g, z, v, zh, vh, hh), b: Tr.Backs(False{}, N.Prog.two(g), zh, vh), h: Returned([T()], g, z, v)) -> X:
  match on h:
    case Tuple{+a, Tuple{+e, _}} Inl{Tuple{+d, Tuple{+u, Tuple{+gs, Tuple{_, Tuple{_, k}}}}}}:
      Tr.backs.not(X, N.Prog.two(g), z, v, k, (%a : Tr.Backs(False{}, N.Prog.two(g), _, v); (%e : Tr.Backs(False{}, N.Prog.two(g), zh, _); b)))
    case _ Inr{Tuple{_, Tuple{_, Tuple{_, Tuple{_, h}}}}}:
      Empty.absurd(X, h)

# LEMMA
def returned.not(as: Tr.Acts(), -X: Type, +g: N.Prog, +z: S.Cpu, +v: Mm.Buffers, +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), b: Tr.Backs(False{}, N.Prog.two(g), zh, vh), on: Tr.On(as, g, z, v, zh, vh, hh), h: Returned(Tr.Join(as, [T()]), g, z, v)) -> X:
  match as on h:
    case Nil{} on h:
      returned.last(X, g, z, v, zh, vh, hh, on, b, h)
    case Con{+a, +r} Inl{Tuple{+d1, Tuple{+u, Tuple{+gs, Tuple{+ks, Tuple{Tuple{+s, o}, Tuple{_, i}}}}}}} Inl{k}:
      back.at(a, X, g, z, v, d1, u, gs, s, k, out.calm(a, g, z, v, d1, u, o))
    case Con{+a, +r} Inr{Tuple{+d1, Tuple{+u, Tuple{Tuple{+s, o}, i}}}} Inl{k}:
      back.at(a, X, g, z, v, d1, u, Nil{}, s, k, o)
    case Con{+a, +r} Inl{Tuple{+d1, Tuple{+u, Tuple{+gs, Tuple{+ks, Tuple{Tuple{+s, _}, Tuple{_, i}}}}}}} Inr{Tuple{+d2, Tuple{+u2, Tuple{+gs2, Tuple{s2, k}}}}}:
      returned.not(r, X, g, d1, u, zh, vh, ks, b, Tr.in.on(r, g, d1, u, zh, vh, ks, i), returned.at(Tr.Join(r, [T()]), g, d2, u2, gs2, d1, u, gs, Tr.step.one(a, N.Prog.two(g), z, v, d2, u2, gs2, d1, u, gs, s2, s), k))
    case Con{+a, +r} Inr{Tuple{+d1, Tuple{+u, Tuple{Tuple{+s, _}, i}}}} Inr{Tuple{+d2, Tuple{+u2, Tuple{+gs2, Tuple{s2, k}}}}}:
      returned.not(r, X, g, d1, u, zh, vh, hh, b, i, returned.at(Tr.Join(r, [T()]), g, d2, u2, gs2, d1, u, Nil{}, Tr.step.one(a, N.Prog.two(g), z, v, d2, u2, gs2, d1, u, Nil{}, s2, s), k))

def onward(+p: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Pose, +cs: S.Cells, +d: Pose, +zb: S.Cpu, +ub: Mm.Buffers, +hb: N.Halfs(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +u: Mm.Buffers, +z2: S.Cpu, +q: Tr.Acts(), +e: {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}, le: Gc.Le(1n+Len(q), p), on: Gc.And(Rest(q, g, zb, ub, zh, vh, hh), Sy.Hosted(q, False{}, l, N.Prog.two(g), zb, ub)), +no: {Takes(Pose.call(d)) == False{} : Bool}, nx: Next(1n, g, x, l, c, cs, d, zb, ub, hb),
  f: Loop(p, g, x, l, zh, vh, hh, u, z2)) -> Meets(g, x, l, c, cs, zh, vh, z2, u, hh):
  match d no nx:
    case Pose{+d0, +w, +m, +s, +zs} no Tuple{+b, Tuple{_, Tuple{_, Tuple{_, Tuple{+st, he}}}}}:
      lift(g, x, l, c, cs, Pose{d0, w, m, s, zs}, m, zh, vh, z2, u, hh, e, no, b, st, f(Pose{d0, w, m, s, zs})(zb)(ub)(S.Cells.with(cs, m))(q)(le)(he)(on))

# the last turn of the steps as, from where the lane is
def aimed.at(+as: Tr.Acts(), +g: N.Prog, +d: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), +d2: S.Cpu, +u2: Mm.Buffers, +gs2: N.Halfs(), o: Tr.One(d, u, gs, d2, u2, gs2), h: Aimed(as, g, d, u)) -> Aimed(as, g, d2, u2):
  match o:
    case Tuple{+a, Tuple{+b, _}}:
      %a : Aimed(as, g, _, u2)
      %b : Aimed(as, g, d, _)
      h

def aimed.one(+g: N.Prog, +z: S.Cpu, +v: Mm.Buffers, +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), on: Tr.In(Nil{}, g, z, v, zh, vh, hh), h: Ai.Aimed(g, z, v)) -> Ai.Aimed(g, zh, vh):
  match on:
    case Tuple{+a, Tuple{+e, _}}:
      %Equal.sym(S.Cpu, zh, z, a) : Ai.Aimed(g, _, vh)
      %Equal.sym(Mm.Buffers, vh, v, e) : Ai.Aimed(g, z, _)
      h

def Aim.on(+a: Tr.Act, +q: Tr.Acts(), +g: N.Prog, +z: S.Cpu, +v: Mm.Buffers) -> Data:
  Hp.Ex(S.Cpu, d => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), gs => Gc.And(Tr.Step(a, N.Prog.two(g), z, v, d, u, gs), Aimed(q, g, d, u)))))

def aimed.tail(+a: Tr.Act, r: Tr.Acts(), +g: N.Prog, +z: S.Cpu, +v: Mm.Buffers, h: Aimed(Con{a, Tr.Join(r, [T()])}, g, z, v)) -> Aim.on(a, Tr.Join(r, [T()]), g, z, v):
  match r h:
    case Nil{} h:
      h
    case Con{+b, +s} h:
      h

def aimed.step(+a: Tr.Act, +r: Tr.Acts(), +g: N.Prog, +z: S.Cpu, +v: Mm.Buffers, +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), on: Tr.On(Con{a, r}, g, z, v, zh, vh, hh), h: Aim.on(a, Tr.Join(r, [T()]), g, z, v),
  f: @+d: S.Cpu -> @+u: Mm.Buffers -> @+hs: N.Halfs() -> Tr.On(r, g, d, u, zh, vh, hs) -> Aimed(Tr.Join(r, [T()]), g, d, u) -> Ai.Aimed(g, zh, vh)) -> Ai.Aimed(g, zh, vh):
  match on h:
    case Inl{Tuple{+d1, Tuple{+u, Tuple{+gs, Tuple{+ks, Tuple{Tuple{+s, _}, Tuple{_, i}}}}}}} Tuple{+d2, Tuple{+u2, Tuple{+gs2, Tuple{s2, k}}}}:
      f(d1)(u)(ks)(Tr.in.on(r, g, d1, u, zh, vh, ks, i))(aimed.at(Tr.Join(r, [T()]), g, d2, u2, gs2, d1, u, gs, Tr.step.one(a, N.Prog.two(g), z, v, d2, u2, gs2, d1, u, gs, s2, s), k))
    case Inr{Tuple{+d1, Tuple{+u, Tuple{Tuple{+s, _}, i}}}} Tuple{+d2, Tuple{+u2, Tuple{+gs2, Tuple{s2, k}}}}:
      f(d1)(u)(hh)(i)(aimed.at(Tr.Join(r, [T()]), g, d2, u2, gs2, d1, u, Nil{}, Tr.step.one(a, N.Prog.two(g), z, v, d2, u2, gs2, d1, u, Nil{}, s2, s), k))

# LEMMA
def aimed.last(as: Tr.Acts(), +g: N.Prog, +z: S.Cpu, +v: Mm.Buffers, +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), on: Tr.On(as, g, z, v, zh, vh, hh), h: Aimed(Tr.Join(as, [T()]), g, z, v)) -> Ai.Aimed(g, zh, vh):
  match as on h:
    case Nil{} on h:
      aimed.one(g, z, v, zh, vh, hh, on, h)
    case Con{+a, +r} on h:
      aimed.step(a, r, g, z, v, zh, vh, hh, on, aimed.tail(a, r, g, z, v, h), +d => +u => +hs => on2 => h2 => aimed.last(r, g, d, u, zh, vh, hs, on2, h2))

def arrived(+p: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts(), +bs: Tr.Acts(), +r: Tr.Acts(), +d: Pose, +zb: S.Cpu, +ub: Mm.Buffers, +hb: N.Halfs(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +u: Mm.Buffers, +z2: S.Cpu, +e: {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()},
  +le: Gc.Le(1n+Len(as), 1n+p), +on: Tr.On(as, g, z, v, zh, vh, hh), +ho: Sy.Hosted(as, False{}, l, N.Prog.two(g), z, v), +st: Tr.Step(T(), N.Prog.two(g), zh, vh, z2, u, Nil{}), +lt: {Tr.Ends.turn(bs) == True{} : Bool}, +tr: Tr.Track(bs, N.Prog.two(g), z, v, zb, ub, hb), +en: {N.Enters(g, zb) == True{} : Bool}, +tk: Gc.Alt(Ended(bs, True{}, N.Prog.two(g), z, v), {Takes(Pose.call(d)) == False{} : Bool}), +ai: Aimed(bs, g, z, v), nx: Next(1n, g, x, l, c, cs, d, zb, ub, hb), f: Loop(p, g, x, l, zh, vh, hh, u, z2), h: Snoc(as, bs, r)) ->
  Meets(g, x, l, c, cs, zh, vh, z2, u, hh):
  match h:
    case Inl{Tuple{_, +j}}:
      whole(g, x, l, c, cs, d, zb, ub, hb, zh, vh, z2, u, hh, aimed.last(as, g, z, v, zh, vh, hh, on, (%j : Aimed(_, g, z, v); ai)), Tr.same(bs, N.Prog.two(g), z, v, zb, ub, hb, z2, u, hh, tr, (%Equal.sym(Tr.Acts(), bs, Tr.Join(as, [T()]), j) : Tr.Track(_, N.Prog.two(g), z, v, z2, u, hh); track.snoc(as, N.Prog.two(g), z, v, zh, vh, hh, z2, u, Tr.on.track(as, g, z, v, zh, vh, hh, on), st))), nx)
    case Inr{Tuple{+q, Tuple{_, +j}}}:
      onward(p, g, x, l, c, cs, d, zb, ub, hb, zh, vh, hh, u, z2, q, e, shorter(bs, q, p, lt, (%j : Gc.Le(1n+Len(_), 1n+p); le)), (cut(bs, q, g, z, v, zb, ub, hb, zh, vh, hh, en, tr, Tr.cut(bs, q, g, z, v, zh, vh, hh, lt, (%j : Tr.On(_, g, z, v, zh, vh, hh); on))), Ho.cut(bs, q, False{}, l, N.Prog.two(g), z, v, zb, ub, hb, lt, tr, (%j : Sy.Hosted(_, False{}, l, N.Prog.two(g), z, v); ho))), free.of(bs, g, z, v, zb, ub, hb, Takes(Pose.call(d)), tr, en, tk, calmed(bs, q, g, z, v, zh, vh, hh, lt, (%j : Tr.On(_, g, z, v, zh, vh, hh); on))), nx, f)

def cases(+p: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +u: Mm.Buffers, +z2: S.Cpu, +le: Gc.Le(1n+Len(as), 1n+p), +he: Here(g, x, l, c, z, v, cs), +on: Tr.On(as, g, z, v, zh, vh, hh), +ho: Sy.Hosted(as, False{}, l, N.Prog.two(g), z, v), +st: Tr.Step(T(), N.Prog.two(g), zh, vh, z2, u, Nil{}),
  +b: Tr.Backs(False{}, N.Prog.two(g), zh, vh), f: Loop(p, g, x, l, zh, vh, hh, u, z2), h: Gc.Alt(Near(x, c), Gc.Alt(Returned(Tr.Join(as, [T()]), g, z, v), Arrived(g, x, l, c, z, v, cs, Tr.Join(as, [T()]))))) -> Meets(g, x, l, c, cs, zh, vh, z2, u, hh):
  match h:
    case Inl{w}:
      Inl{w}
    case Inr{Inl{k}}:
      returned.not(as, Meets(g, x, l, c, cs, zh, vh, z2, u, hh), g, z, v, zh, vh, hh, b, on, k)
    case Inr{Inr{Tuple{+bs, Tuple{+r, Tuple{+d, Tuple{+zb, Tuple{+ub, Tuple{+hb, Tuple{+j, Tuple{+lt, Tuple{tr, Tuple{+en, Tuple{Tuple{+tk, +ai}, nx}}}}}}}}}}}}}:
      arrived(p, g, x, l, c, z, v, cs, as, bs, r, d, zb, ub, hb, zh, vh, hh, u, z2, same.blocks(g, x, l, c, z, v, cs, he), le, on, ho, st, lt, tr, en, tk, ai, nx, f, snoc(as, bs, r, j))

def loop(p: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +u: Mm.Buffers, +z2: S.Cpu, +st: Tr.Step(T(), N.Prog.two(g), zh, vh, z2, u, Nil{}), +en: {N.Enters(g, z2) == True{} : Bool}, +b: Tr.Backs(False{}, N.Prog.two(g), zh, vh), +po: Tr.Poor(l, N.Prog.two(g), zh, vh), fs: Firsts(p)) -> Loop(p, g, x, l, zh, vh, hh, u, z2):
  match p fs:
    case 0n _:
      +c => +z => +v => +cs => +as => le => he => on => K.ff(Meets(g, x, l, c, cs, zh, vh, z2, u, hh), le)
    case 1n+(+q) Tuple{f, more}:
      +c => +z => +v => +cs => +as => +le => +he => +on =>
        (+on1 = {K.p2.fst(Tr.On(as, g, z, v, zh, vh, hh), Sy.Hosted(as, False{}, l, N.Prog.two(g), z, v), on) : Tr.On(as, g, z, v, zh, vh, hh)};
          +ho = {K.p2.snd(Tr.On(as, g, z, v, zh, vh, hh), Sy.Hosted(as, False{}, l, N.Prog.two(g), z, v), on) : Sy.Hosted(as, False{}, l, N.Prog.two(g), z, v)};
          cases(q, g, x, l, c, z, v, cs, as, zh, vh, hh, u, z2, le, he, on1, ho, st, b, loop(q, g, x, l, zh, vh, hh, u, z2, st, en, b, po, more),
            f(g)(x)(l)(c)(z)(v)(cs)(as)(zh)(vh)(hh)(z2)(u)(he)(on)(st)(po)(en)))

def meets.of(+g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +u: Mm.Buffers, +z2: S.Cpu, he: Here(g, x, l, c, z, v, cs), h: Hp.Ex(Tr.Acts(), as => Ho.On(as, False{}, l, g, z, v, zh, vh, hh)), +st: Tr.Step(T(), N.Prog.two(g), zh, vh, z2, u, Nil{}), +en: {N.Enters(g, z2) == True{} : Bool}, +b: Tr.Backs(False{}, N.Prog.two(g), zh, vh), +po: Tr.Poor(l, N.Prog.two(g), zh, vh), f: @+k: Nat -> Firsts(k)) ->
  Meets(g, x, l, c, cs, zh, vh, z2, u, hh):
  match h:
    case Tuple{+as, on}:
      loop(1n+Len(as), g, x, l, zh, vh, hh, u, z2, st, en, b, po, f(1n+Len(as)))(c)(z)(v)(cs)(as)(K.le.refl(1n+Len(as)))(he)(on)

# LAW Meets.law, from First.law as often as it is needed
def meets(f: @+k: Nat -> Firsts(k)) -> Meets.law():
  +g => +x => +l => +c => +z => +v => +cs => +j => +zh => +vh => +la => +hh => +u => +z2 => he => h => st => en => b => po => meets.of(g, x, l, c, z, v, cs, zh, vh, hh, u, z2, he, Ho.of.since(j, l, g, z, v, zh, vh, la, hh, h), st, en, b, po, f)
