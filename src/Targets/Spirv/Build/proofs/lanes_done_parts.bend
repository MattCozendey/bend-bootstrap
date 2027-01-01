# The parts of the way from the end of a turn to the first call of the next one
# =============================================================================
#
# FOUR LAWS, open. Each is for the first lane, for both modules and for each schedule (Way). They are about turns of the plain machine (Ma.Turn), turns at a mark, and answers of the host, from the slice of the lane. Between two parts the lane waits for the host, or
# the host has just answered.
#
#   Said.law     from the last call, Call.done{r}     to what the turn gives: the question 2 or 3, the status 6, or 5
#   Asks.law     from there, behind a question 3      to the question 1 for 0 bytes: how long is the input
#   Takes.law    from the length of an input          to the question 1 for its bytes, or 5
#   First.law    from the input in the memory         to the first call of the next turn, or 6, or 5
#
# Asks.law begins also at the start of Turn.out of ../../Link/impl.bend: so the last three are the way from the start of the program to its first call (Ahead.law of ./lanes_x2_first.bend).
#
# WHAT EACH PROOF NEEDS: Ways.law of ./lanes_ways.bend for the turns, the lemmas of ../../Link/proofs/turn.bend for the instructions of Turn.out between the calls, and for each call the run of Native
#   - with no limit: that is there. Said: FACT ends.along of ./lane_done_way.bend. Takes: FACT allocs.along of ./lane_alloc_way.bend. First: the same for no bytes, and FACT first.along of ./lane_run_way.bend
#   - with the limit of a free driver, for Room and Short: last_alloc.bend, last_runs.bend and own_done_ends.bend of ../../../../Compiler/Select/proofs/own are for each limit
#   - CHECKED (../../../../Compiler/Native/proofs/checked.bend): no fork is made, and the words Two below stay. A rule can shut the spare word. It can not shut the count of the watched frames: Rt.collect of ../../../../Compiler/Runtime/lanes.bend stores it again,
#     as the least of that count, which is 0, and of what it may keep. So for this word the proof has to look at the value. OPEN. By function:
#       Rt.done     own_done_ends.bend (ends), own_done_loop, _put, _byte, _slot, _grow
#       Rt.alloc    last_alloc.bend (allocs), last_grow.bend
#       Rt.run      last_runs.bend (starts, ends), own_turn_begin.bend, own_turn_input.bend, begin_walk.bend, begin_found.bend
#   - how many turns: ./lanes_done_steps.bend. Ways.law gives Most, for each run of Native

import Base
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/own/deep.bend as Dp
import ../../../../Compiler/Select/proofs/own/last.bend as Ls
import ../../../../Compiler/Select/proofs/own/last_alloc.bend as Lo
import ../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../Compiler/Select/proofs/run_open.bend as Op
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Code/impl.bend as Cd
import ../../Link/impl.bend as Lk
import ../../Link/proofs/block.bend as Lb
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/ins.bend as I
import ../../Link/proofs/lane_start.bend as Lt
import ../../Link/proofs/state.bend as St
import ../../Link/proofs/turn.bend as Tn
import ../../Machine/proofs/host/model.bend as Md
import ./lane_done_way.bend as Dw
import ./lane_last.bend as La
import ./lanes_block.bend as Bl
import ./lanes_boots.bend as B
import ./lanes_done_steps.bend as Dn
import ./lanes_follow.bend as Fo
import ./lanes_link.bend as Ln
import ./lanes_now.bend as N
import ../../Machine/proofs/host/rule.bend as Qr
import ../../Machine/proofs/ks.bend as Ks
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ./lanes_steps.bend as T
import ./lanes_flagged.bend as Fg
import ./lanes_jumps.bend as Ju
import ./lanes_learn_deed.bend as Ld
import ./lanes_says.bend as Sy
import ./lanes_solo_call.bend as Ca
import ./lanes_state.bend as S
import ./lanes_track.bend as Tr
import ./lanes_ways.bend as Wy
import ./lanes_words.bend as Lw
import ./lanes_x2.bend as X
import ./lanes_x2_laws.bend as L

def Words() -> Data:
  List<&2, Nt.Wd>

def Bytes() -> Data:
  List<&2, Word(8n)>

def Len(x: Bytes()) -> Nat:
  List.length(&2, Word(8n), x)

# The schedule
# ------------

def Free(+z: X.Fixed) -> Bool:
  X.Run.free(X.Fixed.run(z))

def Between(rest: Tr.Acts(), +g: N.Prog, +d: S.Cpu) -> Data:
  match rest:
    case Nil{}:
      Unit
    case Con{_, _}:
      {N.Enters(g, d) == False{} : Bool}

# no step but the last one comes to the start of a function of the program
def Before(as: Tr.Acts(), +g: N.Prog, +d: S.Cpu, +v: Mm.Buffers) -> Data:
  match as:
    case Nil{}:
      Unit
    case Con{+a, +rest}:
      Hp.Ex(S.Cpu, d1 => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), gs => Gc.And(Tr.Step(a, N.Prog.two(g), d, v, d1, u, gs), Gc.And(Between(rest, g, d1), Before(rest, g, d1, u))))))

# the words 34 and 38 say how many pages there are
def Both(+v: Mm.Buffers) -> Data:
  Gc.And(N.Counted(v), Wy.Count.true(v, 38, 2))

def Cpu.sp(d: S.Cpu) -> U32:
  match d:
    case S.Cpu{_, _, _, sp, _}:
      sp

# The module of many lanes may take over on the way. Then the first lane looks for forks at its first jump with a frame at the depth 1 (Learn of ../../Machine/group.bend), and the word of the cap changes there. A collection that comes later would read it.
# Plain: the turn from d and v is no such jump. It is no jump at the depth 1 and no goto, as Inside of ./lanes_hops.bend says; or the last word that it gives to the function is no frame, and it is not the return of a collection, for which the first lane counts (Collected)
def Plain(+two: Nat, +d: S.Cpu, +v: Mm.Buffers) -> Data:
  Gc.Alt({Qr.Hop.at(Qr.Hop.one(Some{Cpu.sp(d)}), v, Some{Sy.Cpu.pc(d)}) == False{} : Bool},
    Hp.Ex(Tr.Vs(), vs => Hp.Ex(Tr.Vs(), xs => Gc.And(Tr.From(two, vs, d), Gc.And(Ju.Runs(Ks.Turn.head(), vs, v, xs, v),
      Gc.And({Ju.Jump.is_frame(Ld.High(xs)) == False{} : Bool}, {Bool.and(Ju.Jump.is_goto(T.D(xs, Ma.Code())), U32.is_eq(T.D(xs, Ma.XHi()), 1920)) == False{} : Bool}))))))

# the lane looks at the flags of a frame before it jumps there, at each depth: they are in the memory
def Flagged(+two: Nat, +d: S.Cpu, +v: Mm.Buffers) -> Data:
  Hp.Ex(Tr.Vs(), vs => Hp.Ex(Tr.Vs(), xs => Gc.And(Tr.From(two, vs, d), Gc.And(Ju.Runs(Ks.Turn.head(), vs, v, xs, v), Fg.Frames(U32.and(T.D(xs, Ma.Code()), 127), xs, v)))))

# The turn of the lane, and what it leaves: P of the number of its operation
def Left(-P: (U32 -> Tr.Vs() -> Mm.Buffers -> Data), +two: Nat, +d: S.Cpu, +v: Mm.Buffers) -> Data:
  Hp.Ex(Tr.Vs(), vs => Hp.Ex(Tr.Vs(), ws => Hp.Ex(Mm.Buffers, u => Gc.And(Tr.From(two, vs, d), Gc.And(N.Turned(two, vs, v, ws, u), P(T.D(ws, Ma.Code()))(ws)(u))))))

# a turn that makes a frame has the flags of this frame in the memory: Made of ./lanes_flagged.bend
def Noted(+two: Nat, +d: S.Cpu, +v: Mm.Buffers) -> Data:
  Left(k => ws => u => Fg.Made(k, ws, u), two, d, v)

# and this frame is no fork
def Fresh(+two: Nat, +d: S.Cpu, +v: Mm.Buffers) -> Data:
  Left(k => ws => u => Fg.Plain(k, ws, u), two, d, v)

# the words 4 and 5 of the memory are the two halves of the bottom frame (Bottom.word of ../../Machine/group.bend)
# The jump to the first call of a turn, and its frame: it is no return of a collection, and the frame that it gives is the bottom one, whose flags say that it is no fork. bo, fl: the two halves of the frame
def Bottomed(+two: Nat, +d: S.Cpu, +v: Mm.Buffers) -> Data:
  Hp.Ex(Tr.Vs(), vs => Hp.Ex(Tr.Vs(), xs => Hp.Ex(U32, bo => Hp.Ex(U32, fl => Gc.And(Gc.And(Tr.From(two, vs, d), Ju.Runs(Ks.Turn.head(), vs, v, xs, v)),
    Gc.And(Gc.And({Me.Read(v, 1, 4) == Some{bo} : Maybe<&2, U32>}, {Me.Read(v, 1, 5) == Some{fl} : Maybe<&2, U32>}),
      Gc.And({Bool.and(Ju.Jump.is_goto(T.D(xs, Ma.Code())), U32.is_eq(T.D(xs, Ma.XHi()), 1920)) == False{} : Bool},
        Gc.Alt({Ju.Jump.is_frame(Ld.High(xs)) == False{} : Bool}, Gc.And({Ld.Low(xs) == G.Bottom.bytes() : U32}, Gc.And({U32.and(fl, 1) == 0 : U32}, {Bool.and(Ju.Jump.is_goto(T.D(xs, Ma.Code())), U32.is_eq(bo, T.D(xs, Ma.XL()))) == False{} : Bool}))))))))))

# each turn is plain, but the jump to the first call of a turn
def Jump(a: Tr.Act, +call: Bool, +g: N.Prog, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu) -> Data:
  match a:
    case Tr.Act.turn{}:
      Gc.And(Gc.And(Flagged(N.Prog.two(g), d, v), Fresh(N.Prog.two(g), d, v)), Gc.Alt(Plain(N.Prog.two(g), d, v), Gc.And({call == True{} : Bool}, Gc.And({N.Enters(g, d1) == True{} : Bool}, Bottomed(N.Prog.two(g), d, v)))))
    case _:
      Unit

# on the way to the first call of a turn the program has its registers, before each step
def Regs(call: Bool, +v: Mm.Buffers) -> Data:
  Bool.pick(Data, call, B.Regs.there(v), Unit)

# and the jump of each step
def Jumps(a: Tr.Act, +call: Bool, +g: N.Prog, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu) -> Data:
  Gc.And(Regs(call, v), Jump(a, call, g, d, v, d1))

# as Counted of ./lanes_ways.bend, for both words, and of the jumps
def Counted(as: Tr.Acts(), +call: Bool, +waits: Bool, +g: N.Prog, +d: S.Cpu, +v: Mm.Buffers) -> Data:
  match as:
    case Nil{}:
      Unit
    case Con{+a, +rest}:
      Hp.Ex(S.Cpu, d1 => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), gs => Hp.Ex(Bool, b => Gc.And(Gc.And(Tr.Step(a, N.Prog.two(g), d, v, d1, u, gs), Sy.Waits(a, waits, v, u, b)), Gc.And(Gc.And(Wy.Looks(a, N.Prog.two(g), d, v), Jumps(a, call, g, d, v, d1)), Gc.And(Bool.pick(Data, b, Unit, Both(u)), Counted(rest, call, b, g, d1, u))))))))

# The two words of the memory that the start of a dispatch writes: how many frames the lane watches, which is 0, and the spare word. Each question for pages needs them too (Count.zero of ./lanes_boots.bend)
def Two(+y: Rt.Layout) -> List<&2, Gc.Spot>:
  [Gc.Spot{Nat.sub(Rt.Layout.start(y), 960n), 1n}, Gc.Spot{Nat.sub(Rt.Layout.start(y), 1n), 1n}]

# THE FORM OF THE LAWS. Whatever the lane did from d and v on, it is on a way bs to a place as P says, or it was there before; bs has at most n turns and no fork, and the two words stay as they are. call: P is the first call of a turn, and no other one is before it.
# waits: an answer of the host waits at d, and the first turn may read it. group: the turn that comes next at a mark is that of the module of many lanes, or that of the module of one. Two answers of the host are never side by side, and then the program reads true counts of pages
def Way(-P: (S.Cpu -> Mm.Buffers -> Type), +call: Bool, +waits: Bool, +z: X.Fixed, +n: Nat, +d: S.Cpu, +v: Mm.Buffers) -> Type:
  +g = {X.Fixed.g(z) : N.Prog}
  +two = {N.Prog.two(g) : Nat}
  @+group: Bool -> @+as: Tr.Acts() -> @+zh: S.Cpu -> @+vh: Mm.Buffers -> @+hh: N.Halfs() -> Tr.Track(as, two, d, v, zh, vh, hh) -> Sy.Hosted(as, waits, 0n, two, d, v) -> Wy.Single(as) -> Bool.pick(Data, Free(z), Wy.Gives(as, X.Fixed.most(z), two, d, v), Unit) ->
    Sigma<Tr.Acts(), bs => Sigma<S.Cpu, e => Sigma<Mm.Buffers, u => Gc.And(Gc.And(Sy.Along(as, bs), Gc.And(Gc.Le(Wy.Turns(bs), n), Wy.Cells(List.length(&2, Tr.Act, as), bs, group, two, zh, vh))), Gc.And(Tr.Track(bs, two, d, v, e, u, Nil{}), Gc.And(Bool.pick(Data, call, Before(bs, g, d, v), Unit),
      Gc.And(Counted(bs, call, waits, g, d, v), Hp.Ex(Ck.Rule, q => Sy.Says(bs, List.length(&2, Tr.Act, as), waits, q, Two(N.Prog.layout(g)), two, d, v)))))) & P(e)(u)>>>

# The places between the parts
# ----------------------------

# what the link knows, for the host of the first lane
def Env(g: N.Prog, +fx: Ss.Fix, +ds: List<&2, Nat>) -> I.Env:
  match g:
    case N.Prog{_, +n, _, +top, _, +ms}:
      Ln.Env.of(Ln.Fix.source(fx), ds, top, Lw.Nums.ps(n), Lw.Nums.ls(n), Ln.Marks(ms), Nil{}, Md.Unasked())

def Max() -> Nat:
  Dn.Max()

def Eng(+pg: Nat) -> Hp.Eng:
  Dw.Eng(pg, Max(), Nil{})

def Space.of(+y: Rt.Layout, +r: Gc.Regs, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>) -> S.Space:
  S.Space{Rt.Layout.start(y), Rt.Layout.lim(y), Rt.Layout.start(y), Rt.Layout.old(y), r, S.Lay{new, old}}

# THE HEAP of the lane l alone, in the memory m with the registers r: as at a call (Ca.Space, Ca.Places), and as the runs of Native at the end of a turn and at the start of one take it. us: the other registers, w: the place of the watched frames
def Room(+z: X.Fixed, +ev: I.Env, +l: Ls.Lane(), +w: Nat, +us: Words(), +m: Words(), +r: Gc.Regs, +pg: Nat, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +v: Mm.Buffers) -> Data:
  +y = {N.Prog.layout(X.Fixed.g(z)) : Rt.Layout}
  +s = {Space.of(y, r, new, old) : S.Space}
  Gc.And(Gc.And(Ca.Space(X.Fixed.g(z), X.Fixed.x(z), m, s, v), Ca.Places(X.Fixed.g(z), m, s, v)), Gc.And(Gc.And({Nat.add(w, S.Watch.words()) == Rt.Layout.start(y) : Nat}, Hp.Ex(Words(), m0 => {Ls.rec(l) == La.Rec(Bl.Space.places(s), Nil{}, w, m0, Eng(pg)) : Ls.Rec})),
    Gc.And(Lo.Given(Gc.Lim.none{}, l, y, us, I.Env.fs(ev), w, Eng(pg)), Gc.And(Ls.Live(l, y, Gc.Lim.none{}, Max(), r, Eng(pg), new, old), Ow.Flats(Ls.own(l), m, Max())))))

# The code from there on is that of `runs` in Turn.out, which calls Rt.run
def Runs() -> Nat:
  7n

# and this is the jump to the start of Turn.out, behind the question 3
def Again() -> Nat:
  15n

# the last place of the start of a program, Boot.out of ../group.bend: the jump to the start of Turn.out. It has the number 99, as Turn.out has fewer places
def Enter() -> Nat:
  99n

def Enter.code() -> List<&2, Cd.Instr>:
  Tn.Out.xs(Cd.Jump.put(Nil{}, Cd.Word32.fn{Lk.Fn.turn()}, 0n, 0n, Lk.Stop(5, Lk.End())))

def Turn.code(+i: Nat) -> List<&2, Cd.Instr>:
  Bool.pick(List<&2, Cd.Instr>, Nat.is_eq(i, Enter()), Enter.code(), List.drop(&2, Cd.Instr, Tn.Out.xs(Lk.Turn.out()), i))

# the lane goes on in Turn.out, behind i instructions, with the locals ws and the state st of Native
def Code.at(+ev: I.Env, +i: Nat, +ws: Words(), +st: I.St, +d: S.Cpu, +v: Mm.Buffers) -> Data:
  Hp.Ex(Bool, b => Hp.Ex(U32, pc => Hp.Ex(U32, kc => Gc.And(Gc.And(Lt.Stands(ev, st, v), I.Env.pe(ev, v)), Gc.And(St.Words(ws, I.Env.n(ev), v, 0, Fr.Fp(0n, I.Env.top(ev), b)),
    Gc.And(Lb.Block(Turn.code(i), I.Env.n(I.Env.at(ev, Lk.Fn.turn())), v, pc, kc), {d == S.Cpu{pc, Gr.U(Fr.Fp(0n, I.Env.top(ev), b)), Gr.U(Fr.Alt(0n, I.Env.top(ev), b)), 0, 4294967295} : S.Cpu}))))))

# and all that is there between two turns of the program: the program, buffers with whole pages, and no scan
def Calm(+z: X.Fixed, +ev: I.Env, +i: Nat, +ws: Words(), +us: Words(), +m: Words(), +r: Gc.Regs, +pg: Nat, +d: S.Cpu, +v: Mm.Buffers) -> Data:
  Gc.And(Code.at(ev, i, ws, I.St{m, Dw.Regs(r, us), pg}, d, v), Gc.And(N.Scan.none(v, N.Prog.two(X.Fixed.g(z))), Ca.Home(X.Fixed.g(z), X.Fixed.x(z), v)))

# The lane goes on behind i instructions of Turn.out. The function f of the next turn is in the memory, or there is none: then this is the first turn
def Rests(+z: X.Fixed, +f: Maybe<&2, Fl.Val>, +i: Nat, +d: S.Cpu, +v: Mm.Buffers) -> Data:
  Gc.And(Ss.T(Op.Next.is_good(f)), Hp.Ex(List<&2, Nat>, ds => Hp.Ex(Ls.Lane(), l => Hp.Ex(Nat, w => Hp.Ex(Words(), us => Hp.Ex(Words(), m => Hp.Ex(Gc.Regs, r => Hp.Ex(Nat, pg => Hp.Ex(List<&2, Gc.Spot>, new => Hp.Ex(List<&2, Gc.Spot>, old =>
    Gc.And(Calm(z, Env(X.Fixed.g(z), X.Fixed.x(z), ds), i, Nil{}, us, m, r, pg, d, v), Gc.And(Room(z, Env(X.Fixed.g(z), X.Fixed.x(z), ds), l, w, us, m, r, pg, new, old, v), Ow.Holds(Ls.own(l), Op.Next.tree(f), m, new, old, Gc.Regs.next(r))))))))))))))

# BEFORE THE QUESTION for an input: at the start of Turn.out, or before a jump to it. That is behind the question 3, or at the end of the start of a program
def Wants(+z: X.Fixed, +f: Maybe<&2, Fl.Val>, +d: S.Cpu, +v: Mm.Buffers) -> Data:
  Gc.Alt(Rests(z, f, 0n, d, v), Gc.Alt(Rests(z, f, Again(), d, v), Rests(z, f, Enter(), d, v)))

# THE HOST HAS SAID how many bytes the input x has
def Told(+z: X.Fixed, +f: Maybe<&2, Fl.Val>, +x: Bytes(), +d: S.Cpu, +v: Mm.Buffers) -> Data:
  Gc.And(Gc.And({Sv.Spirv.input.fits(Len(x)) == True{} : Bool}, S.Control.is(v, 4, U32.from_nat(Len(x)))), Rests(z, f, 1n, d, v))

# THE INPUT x IS IN THE MEMORY, at a. Rt.run comes next
def Has(+z: X.Fixed, +f: Maybe<&2, Fl.Val>, +x: Bytes(), +d: S.Cpu, +v: Mm.Buffers) -> Data:
  Gc.And(Ss.T(Op.Next.is_good(f)), Hp.Ex(List<&2, Nat>, ds => Hp.Ex(Ls.Lane(), l => Hp.Ex(Nat, w => Hp.Ex(Words(), us => Hp.Ex(Words(), m => Hp.Ex(Gc.Regs, r => Hp.Ex(Nat, pg => Hp.Ex(List<&2, Gc.Spot>, new => Hp.Ex(List<&2, Gc.Spot>, old => Hp.Ex(Nat, a =>
    Gc.And(Calm(z, Env(X.Fixed.g(z), X.Fixed.x(z), ds), Runs(), [Nt.Wd.num{Len(x)}, Nt.Wd.adr{a}], us, m, r, pg, d, v), Gc.And(Room(z, Env(X.Fixed.g(z), X.Fixed.x(z), ds), l, w, us, m, r, pg, new, old, v),
      Dp.Input.is(Ls.at(l, r, pg), N.Prog.layout(X.Fixed.g(z)), Gc.Lim.none{}, Max(), Op.Next.tree(f), x, a, Hp.Turned.goes{[Nt.Wd.adr{a}], m, r, Eng(pg), new, old}))))))))))))))

# no bytes are read from nowhere
def Ready(+z: X.Fixed, +f: Maybe<&2, Fl.Val>, +x: Bytes(), +d: S.Cpu, +v: Mm.Buffers) -> Data:
  Gc.Alt(Has(z, f, x, d, v), Gc.And({x == Nil{} : Bytes()}, Told(z, f, x, d, v)))

# The ends of the parts
# ---------------------

# the run ends for want of memory: not with a free driver
def Short(+z: X.Fixed, +u: Mm.Buffers) -> Data:
  Gc.And(S.Control.is(u, 0, 5), {Free(z) == False{} : Bool})

# n bytes from a on are all behind the base of the first lane, or there are none: so the spare word, which the start of a dispatch writes, is not one of them
def Past(+a: U32, +n: U32) -> Data:
  Gc.Alt({n == 0 : U32}, {U32.is_lt(a, 8192) == False{} : Bool})

# the question is these bytes
def Says(+u: Mm.Buffers, +x: Bytes()) -> Data:
  Hp.Ex(U32, a => Hp.Ex(U32, n => Gc.And(Gc.And(B.Asked(u, a, n), Past(a, n)), {Sv.Spirv.said(u, a, n) == Some{x} : Maybe<&2, Bytes()>})))

def Said.turn(t: Fs.Turn, +z: X.Fixed, +e: S.Cpu, +u: Mm.Buffers) -> Data:
  match t:
    case Fs.Turn.halt{+out}:
      Gc.And(S.Control.is(u, 0, 2), Says(u, out))
    case Fs.Turn.ask{+req, +k}:
      Gc.And(S.Control.is(u, 0, 3), Gc.And(Says(u, req), Wants(z, Some{k}, e, B.Served(u))))
    case Fs.Turn.none{}:
      S.Control.is(u, 0, 6)
    case _:
      Empty

def Said.goal(+z: X.Fixed, +r: Fl.Val, +e: S.Cpu, +u: Mm.Buffers) -> Type:
  Gc.Alt(Short(z, u), Said.turn(Fs.Val.turn(r), z, e, u))

# the question is for 0 bytes. Each answer of the host leaves the lane as Told says
def Asks.goal(+z: X.Fixed, +f: Maybe<&2, Fl.Val>, +e: S.Cpu, +u: Mm.Buffers) -> Type:
  Gc.And(S.Control.is(u, 0, 1), B.Asked(u, 0, 0)) & (@+x: Bytes() -> {Sv.Spirv.input.fits(Len(x)) == True{} : Bool} -> Hp.Ex(Mm.Buffers, w => Gc.And({Sv.Spirv.put(u, 0, 0, x) == Some{w} : Maybe<&2, Mm.Buffers>}, Told(z, f, x, e, B.Served(w)))))

# the question is for the bytes of x, and there is room for them
def Takes.goal(+z: X.Fixed, +f: Maybe<&2, Fl.Val>, +x: Bytes(), +e: S.Cpu, +u: Mm.Buffers) -> Type:
  Gc.Alt(Short(z, u), Gc.And(S.Control.is(u, 0, 1), Hp.Ex(U32, a => Hp.Ex(U32, n => Hp.Ex(Mm.Buffers, w => Gc.And(Gc.And(Gc.And(B.Asked(u, a, n), Past(a, n)), {Sv.Spirv.is_short(x, n) == False{} : Bool}), Gc.And({Sv.Spirv.put(u, a, n, x) == Some{w} : Maybe<&2, Mm.Buffers>}, Has(z, f, x, e, B.Served(w)))))))))

def First.goal(+z: X.Fixed, +f: Maybe<&2, Fl.Val>, +x: Bytes(), +e: S.Cpu, +u: Mm.Buffers) -> Type:
  Either<Gc.Alt(Short(z, u), Gc.And(S.Control.is(u, 0, 6), N.Stuck(X.Fixed.g(z), X.Start(f, x)))), (Gc.And({N.Enters(X.Fixed.g(z), e) == True{} : Bool}, Gc.And(N.Counted(u), Gc.And(B.Regs.there(u), B.Short.exact(X.Fixed.two(z), u)))) & B.Arrives(X.Fixed.g(z), X.Fixed.x(z), X.Start(f, x), e, u))>

# THE LAWS
# --------

# LAW, open. The turn of s ended with r, and the host still has the responses xs. The first lane stands at Call.done{r}
def Said.law() -> Type:
  @+z: X.Fixed -> @+s: Fl.Step -> @+xs: X.Bs() -> @+r: Fl.Val -> @+m: Words() -> @+x: S.Space -> @+d: S.Cpu -> @+v: Mm.Buffers -> L.Turn.at(z, s, xs) -> Ca.Home(X.Fixed.g(z), X.Fixed.x(z), v) -> Ca.At(X.Fixed.g(z), X.Fixed.x(z), s, Ss.Call.done{r}, m, x, d, v) ->
    Way(e => u => Said.goal(z, r, e, u), False{}, False{}, z, Dn.Said.turns(X.Fixed.x(z), r), d, v)

# LAW, open
def Asks.law() -> Type:
  @+z: X.Fixed -> @+f: Maybe<&2, Fl.Val> -> @+d: S.Cpu -> @+v: Mm.Buffers -> X.Fixed.fine(z) -> Wants(z, f, d, v) -> Way(e => u => Asks.goal(z, f, e, u), False{}, False{}, z, Dn.Asks.turns(X.Fixed.x(z)), d, v)

# LAW, open. The next turn is that of f on x, which is not empty, and behind it the host has the responses xs
def Takes.law() -> Type:
  @+z: X.Fixed -> @+f: Maybe<&2, Fl.Val> -> @+x: Bytes() -> @+xs: X.Bs() -> @+d: S.Cpu -> @+v: Mm.Buffers -> L.Turn.at(z, X.Start(f, x), xs) -> Gc.Le(1n, Len(x)) -> Told(z, f, x, d, v) -> Way(e => u => Takes.goal(z, f, x, e, u), False{}, True{}, z, Dn.Takes.turns(X.Fixed.x(z), Len(x)), d, v)

# LAW, open
def First.law() -> Type:
  @+z: X.Fixed -> @+f: Maybe<&2, Fl.Val> -> @+x: Bytes() -> @+xs: X.Bs() -> @+d: S.Cpu -> @+v: Mm.Buffers -> L.Turn.at(z, X.Start(f, x), xs) -> Ready(z, f, x, d, v) -> Way(e => u => First.goal(z, f, x, e, u), True{}, True{}, z, Dn.Takes.turns(X.Fixed.x(z), Len(x)), d, v)
