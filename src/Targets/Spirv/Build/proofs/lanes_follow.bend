import Base
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/like_same.bend as Sa
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/rule.bend as Qr
import ../../Machine/proofs/host/sure.bend as Su
import ../../Machine/proofs/host/mark.bend as Mk
import ../../Machine/proofs/host/turns.bend as Tu
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/may_loose.bend as Ls
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_track.bend as Tr

# The steps of a lane and those of the host model, side by side
# =============================================================
#
# Follow.law: for each way of a lane (Tr.Track) there are rounds, answers of the host and pages that nobody asked for, so that the guarded steps of ../../Machine/proofs/host/mark.bend go side by side with it (Par), and behind it
# the lane can go on as the model does. What Link/proofs shows of those steps, for each choice, holds then of the way that the lane really had.
#
# The two states are not the same. In the lane, words of control have other numbers that the program does not read, a buffer may be longer, because other lanes asked for more of it, and the memory may have pages of which
# the program has not looked yet: the model gives them when it looks.
#
# At a mark of Rt.scan or Rt.slide the model does what the lane does: the turn with the cells (Tr.Act.bulk), or a plain one. The mark at the front of a block is a jump for the model, and for the lane too, when it does not go to
# the early copy of the block (Stays).

# The host
# --------

# the buffer b has p pages
def Pages(+v: Mm.Buffers, +b: U32, +p: U32) -> Data:
  Gc.And({U32.is_lt(p, 65536) == True{} : Bool}, {W.Size(v, b) == Some{U32.mul(p, 16384)} : Maybe<&2, U32>})

def Size.same(+v: Mm.Buffers, +w: Mm.Buffers, +b: U32) -> Data:
  {W.Size(w, b) == W.Size(v, b) : Maybe<&2, U32>}

def Word.same(+v: Mm.Buffers, +w: Mm.Buffers, +i: U32) -> Data:
  {Me.Read(w, 0, i) == Me.Read(v, 0, i) : Maybe<&2, U32>}

# the word that says how many pages the buffer b has
def Count(b: U32) -> U32:
  match b:
    case 1:
      34
    case _:
      38

# the lane asks for pages of the memory
def Wants(+v: Mm.Buffers) -> Data:
  Gc.And(S.Control.is(v, 0, 4), S.Control.is(v, 3, 1))

# the program asked for y more pages of the buffer b, which has p. Now there are q: p, or at least p + y, and no more than Md.Cap(most). The answer is in the words 4 and 5, and in the word that counts the pages of b
# (Owner.start of ../../Machine/group.bend). The first module has no Owner.start: there this word stays, and the program writes it in the next turn (Grow.put of ../../Code/impl.bend)
def Granted(+most: U32, +v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Hp.Ex(U32, b => Hp.Ex(U32, y => Hp.Ex(U32, p => Hp.Ex(U32, q => Gc.And(Gc.And(Gc.Alt({b == 1 : U32}, {b == 2 : U32}), Gc.And(S.Control.is(v, 3, b), S.Control.is(v, 4, y))),
    Gc.And(Gc.And(Pages(v, b, p), Pages(w, b, q)), Gc.And(Gc.And(S.Control.is(w, 4, q), Gc.And(S.Control.is(w, 5, 0), Gc.Alt(S.Control.is(w, Count(b), q), Word.same(v, w, Count(b))))),
      Gc.And({U32.is_le(q, Md.Cap(most)) == True{} : Bool}, Gc.Alt({p == q : U32}, Gc.Le(Nat.add(U32.to_nat(p), U32.to_nat(y)), U32.to_nat(q)))))))))))

# What the host puts, beside N.Break.puts. A lane with a host: when the program asked, Granted. The memory may get longer although it did not ask, and then the word 34 has how many pages there are; it stays only when the program asked for the memory. The arrays get longer only when it
# asked for them. A lane without a host gets the answer 0, and its counts stay
def Answers(host: Bool, +most: U32, +v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  match host:
    case True{}:
      Gc.And(Gc.Alt(S.Control.is(v, 0, 0), Granted(most, v, w)), Gc.And(Gc.Alt(Gc.And(S.Control.is(v, 0, 4), S.Control.is(v, 3, 2)), Gc.And(Size.same(v, w, 2), Word.same(v, w, 38))),
        Hp.Ex(U32, p => Hp.Ex(U32, q => Gc.And(Gc.And(Pages(v, 1, p), Pages(w, 1, q)), Gc.Alt(Gc.And({p == q : U32}, Gc.Alt(Word.same(v, w, 34), S.Control.is(w, 34, q))), Gc.And(Gc.Alt(S.Control.is(w, 34, q), Gc.And(Wants(v), Word.same(v, w, 34))), Gc.And({U32.is_le(p, q) == True{} : Bool}, {U32.is_le(q, Md.Cap(most)) == True{} : Bool}))))))))
    case False{}:
      Gc.And(Gc.Alt(S.Control.is(v, 0, 0), Gc.And(S.Control.is(w, 4, 0), S.Control.is(w, 5, 0))), Gc.And(Word.same(v, w, 34), Gc.And(Word.same(v, w, 38), Size.same(v, w, 2))))

# The same, and what Stands of ../../Link/proofs/lane_start.bend asks behind it: no host writes the word 1, and the word 5 is 0
def Puts(+host: Bool, +most: U32, +v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(Answers(host, most, v, w), N.Served.low(v, w))

def puts.of(+host: Bool, +most: U32, +v: Mm.Buffers, +w: Mm.Buffers, h: Puts(host, most, v, w)) -> Answers(host, most, v, w):
  (a, _) = h
  a

# The host of the lane l: only the first lane has one
def Host.of(l: Nat) -> U32:
  match l:
    case 0n:
      Md.Unasked()
    case 1n+_:
      65536

def Cpu.pc(d: S.Cpu) -> U32:
  match d:
    case S.Cpu{pc, _, _, _, _}:
      pc

# A turn with a mark of Rt.slide or Rt.scan, or one with the number 3, that goes on where its instruction says (its word 3). The turn at the front of a block may go to the early copy of the block too (Go.early of ../../Machine/group.bend): there the lane
# is at a new call, and the way ends before it
def Stays(+v: Mm.Buffers, +d: S.Cpu, +d1: S.Cpu) -> Data:
  Gc.Alt({Mk.At(v, Cpu.pc(d)) == True{} : Bool}, Hp.Ex(U32, n => Gc.And(Gc.And(Gc.And({Me.Read(v, 3, Cpu.pc(d)) == Some{189} : Maybe<&2, U32>}, {Me.Read(v, 3, U32.add(Cpu.pc(d), 1)) == Some{3} : Maybe<&2, U32>}), {Me.Read(v, 3, U32.add(Cpu.pc(d), 3)) == Some{n} : Maybe<&2, U32>}), {Cpu.pc(d1) == U32.add(Cpu.pc(d), n) : U32})))

# What the host puts on the way as is what a host puts: an answer to a question, or more memory that the lanes need (N.Break.next). A turn with a mark stays
def Hosted(as: Tr.Acts(), +waits: Bool, +most: U32, +two: Nat, +d: S.Cpu, +v: Mm.Buffers) -> Data:
  match as:
    case Nil{}:
      Unit
    case Con{Tr.Act.host{+w}, rest}:
      Hp.Ex(Bool, b => Gc.And(Gc.And(N.Break.next(waits, v, w, b), Puts(Md.Has.host(most), most, v, w)), Hosted(rest, b, most, two, d, w)))
    case Con{Tr.Act.turn{}, rest}:
      Hp.Ex(S.Cpu, d1 => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), gs => Gc.And(Tr.Step(Tr.Act.turn{}, two, d, v, d1, u, gs), Hosted(rest, False{}, most, two, d1, u)))))
    case Con{Tr.Act.bulk{+d1, +u}, rest}:
      Gc.And(Stays(v, d, d1), Hosted(rest, False{}, most, two, d1, u))

# Two states that a program does not tell apart
# ---------------------------------------------

# The words of control that may differ. Those that the program never reads; the words 34 and 38, of which Pages.like speaks; and the question and its answer: the words 3 and 4 when the program did not just ask for pages, the words 4
# and 5 when no answer waits
def Free(i: U32, +asked: Bool, +waits: Bool) -> Bool:
  match i:
    case 1: True{}
    case 2: True{}
    case 3: Bool.not(asked)
    case 4: Bool.not(asked || waits)
    case 5: Bool.not(waits)
    case 6: True{}
    case 7: True{}
    case 8: True{}
    case 9: True{}
    case 10: True{}
    case 34: True{}
    case 38: True{}
    case _: False{}

def Words.like(n: Nat, +asked: Bool, +waits: Bool, +m: Mm.Buffers, +v: Mm.Buffers) -> Data:
  match n:
    case 0n:
      Unit
    case 1n++p:
      Gc.And(Gc.Alt({Free(Gr.U(p), asked, waits) == True{} : Bool}, Word.same(m, v, Gr.U(p))), Words.like(p, asked, waits, m, v))

# behind a question for pages no turn of the model may read the word that counts them, until the program writes it (Stale of ../../Machine/proofs/host/sure.bend)
def Untold(+m: Mm.Buffers, +i: U32) -> Data:
  S.Control.is(m, i, 65536)

# With a host, the lane has no fewer pages of the memory than the model. Its word 34 is the one of the model, or a number of pages between the two: so a program that finds the number of its pages in the model finds that of the lane
# after the model gave as many. While the lane asks for more, the word is not said: the answer comes before a turn that reads it. The arrays have as many pages in both, and the word 38 of the lane says how many, or it is the one of the
# model, or no turn of the model may read it (Untold). Without a host both words are the same
def Pages.like(host: Bool, +m: Mm.Buffers, +v: Mm.Buffers) -> Data:
  match host:
    case True{}:
      Gc.And(Gc.And(Size.same(m, v, 2), Gc.Alt(Word.same(m, v, 38), Gc.Alt(Hp.Ex(U32, x => Gc.And(Pages(v, 2, x), S.Control.is(v, 38, x))), Untold(m, 38)))), Hp.Ex(U32, p => Hp.Ex(U32, q => Gc.And({U32.is_le(p, q) == True{} : Bool}, Gc.And(Gc.And(Pages(m, 1, p), Pages(v, 1, q)),
        Gc.Alt(Word.same(m, v, 34), Gc.Alt(Wants(v), Gc.Alt(Hp.Ex(U32, z => Gc.And(S.Control.is(v, 34, z), Gc.And({U32.is_le(p, z) == True{} : Bool}, {U32.is_le(z, q) == True{} : Bool}))), Untold(m, 34)))))))))
    case False{}:
      Gc.And(Word.same(m, v, 34), Word.same(m, v, 38))

# the program just asked for pages
def Asked(+v: Mm.Buffers) -> Bool:
  U32.is_eq(Sv.Spirv.control(v, 0), 4)

# m are buffers of the model and v those of the lane. The arrays have the same words in both, behind the end too. waits: whether an answer of the host waits
def Alike(+two: Nat, +most: U32, +waits: Bool, +m: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Gc.And({W.Size(m, 0) == Some{Gr.U(Sl.Slice.size(two))} : Maybe<&2, U32>}, Gc.And(Words.like(Sl.Slice.size(two), Asked(v), waits, m, v), Gc.And(Pages.like(Md.Has.host(most), m, v),
    Gc.And(N.Longer(m, v, 1), Gc.And(N.Longer(m, v, 2), Gc.And({Mm.Buffers.at(v, 3) == Mm.Buffers.at(m, 3) : Maybe<&2, Mm.Buffer>}, {Sa.Words.of(Mm.Buffers.at(m, 2)) == Sa.Words.of(Mm.Buffers.at(v, 2)) : Sa.Ws()}))))))

# the model c and the lane, at d with v, are at one place
def Meets(+two: Nat, +most: U32, +waits: Bool, c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers) -> Data:
  match c:
    case Md.Cfg.on{+us, +m, _, _}:
      Gc.And(Tr.From(two, us, d), Alike(two, most, waits, m, v))
    case _:
      Empty

# Side by side
# ------------

#   turn   a step of the model that is a turn, and the same turn of the lane
#   bulk   a step of the model at a mark of Rt.scan or Rt.slide, and the turn with the cells of the lane
#   front  a turn of the model at the front of a block, and the turn with the mark of the lane, which is the same jump
#   end    the model ends a dispatch and starts the next one, and the machine asks nothing: the lane does nothing
#   ask    the model ends a dispatch in which the machine asked for pages, and answers: the host of the lane puts w. lots: it gives all that it can (Lots)
#   rest   the host of the lane puts w although the machine asks nothing: the model does nothing
type Side is Data:
  Side.turn{}
  Side.bulk{d: S.Cpu, w: Mm.Buffers}
  Side.front{d: S.Cpu, w: Mm.Buffers}
  Side.end{}
  Side.ask{w: Mm.Buffers, lots: Bool}
  Side.rest{w: Mm.Buffers}

def Sides() -> Data:
  List<&2, Side>

# what the lane does
def Lane.acts(ss: Sides()) -> Tr.Acts():
  match ss:
    case Nil{}:
      Nil{}
    case Con{Side.turn{}, rest}:
      Con{Tr.Act.turn{}, Lane.acts(rest)}
    case Con{Side.bulk{+d, +w}, rest}:
      Con{Tr.Act.bulk{d, w}, Lane.acts(rest)}
    case Con{Side.front{+d, +w}, rest}:
      Con{Tr.Act.bulk{d, w}, Lane.acts(rest)}
    case Con{Side.end{}, rest}:
      Lane.acts(rest)
    case Con{Side.ask{+w, _}, rest}:
      Con{Tr.Act.host{w}, Lane.acts(rest)}
    case Con{Side.rest{+w}, rest}:
      Con{Tr.Act.host{w}, Lane.acts(rest)}

# how many steps the model does
def Model.steps(ss: Sides()) -> Nat:
  match ss:
    case Nil{}:
      0n
    case Con{Side.rest{_}, rest}:
      Model.steps(rest)
    case Con{_, rest}:
      1n+Model.steps(rest)

# the host puts something only when the machine asks, and it gives all that it can
def Quiet(ss: Sides()) -> Data:
  match ss:
    case Nil{}:
      Unit
    case Con{Side.rest{_}, _}:
      Empty
    case Con{Side.ask{_, +lots}, rest}:
      Gc.And({lots == True{} : Bool}, Quiet(rest))
    case Con{_, rest}:
      Quiet(rest)

# the host gives the pages that the program asked for, when it has so many. A lane without a host gets nothing
def Lots(lots: Bool, +most: U32, +v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  match lots:
    case True{}:
      Gc.Alt({Md.Has.host(most) == False{} : Bool}, Hp.Ex(U32, b => Hp.Ex(U32, y => Hp.Ex(U32, p => Hp.Ex(U32, q => Gc.And(Gc.And(S.Control.is(v, 3, b), S.Control.is(v, 4, y)), Gc.And(Gc.And(Pages(v, b, p), Pages(w, b, q)),
        Gc.Alt({q == U32.add(p, y) : U32}, {U32.is_lt(U32.sub(Md.Cap(most), p), y) == True{} : Bool}))))))))
    case False{}:
      Unit

# The first act of the lane at d with v. group: at a mark of Rt.scan or Rt.slide it is no plain turn. Else it has a mark only when a cell is half moved
def First(group: Bool, ss: Sides(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers) -> Data:
  match ss:
    case Con{Side.end{}, rest}:
      First(group, rest, two, d, v)
    case Con{Side.turn{}, _}:
      {(group && Mk.At(v, Cpu.pc(d))) == False{} : Bool}
    case Con{Side.bulk{_, _}, _}:
      {(group || Bool.not(Mk.Whole(v, two))) == True{} : Bool}
    case Con{Side.front{_, _}, _}:
      {(group || Bool.not(Mk.Whole(v, two))) == True{} : Bool}
    case _:
      Unit

def Turn.touches(+vs: Tr.Vs(), +v: Mm.Buffers) -> T.Touches():
  T.Code.touches(Ma.Turn(), 0, 0, 0, vs, v)

# the variables and the buffers that a turn of the model has: Full and Turn.sees of ../../Machine/proofs/host/sure.bend
def Full(+us: Tr.Vs(), +most: U32) -> Tr.Vs():
  Su.Full(Su.Short(us, most), us)

def Sees(+us: Tr.Vs(), +m: Mm.Buffers, +r: Md.Rest, +most: U32) -> Mm.Buffers:
  Su.Turn.sees(Full(us, most), m, r, most)

# What the model sees in front of a turn is like the lane. When the turn does not read the word 34, how many pages there are, the lane may say another number there than the model: the lane got pages
# of its own, and nobody wrote the number of them, while the model writes it with the pages that it takes.
def Sights(+two: Nat, +most: U32, +vs: Tr.Vs(), +m: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Hp.Ex(Mm.Buffers, y => Gc.And(Gc.Alt({y == v : Mm.Buffers}, Hp.Ex(U32, x => Gc.And({y == Sv.Spirv.with_control(v, 34, x) : Mm.Buffers}, {Ls.Touches.pages(Turn.touches(vs, v)) == False{} : Bool}))), Alike(two, most, False{}, m, y)))


# The turn of the model c with the variables us, which gives the variables ws and the buffers m2, and the one of the lane from v to d1 and u. The model does it on its buffers with the pages that come before it (Su.Turn.sees). Both
# turns start with the same variables, touch the same words and give the same variables: so their forks are the same too (N.Turn.half looks at no buffer)
def Turn.both(+two: Nat, +most: U32, +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers) -> Data:
  Hp.Ex(Tr.Vs(), us => Hp.Ex(Mm.Buffers, m => Hp.Ex(Nat, b => Hp.Ex(Md.Rest, r => Hp.Ex(Tr.Vs(), ws => Hp.Ex(Mm.Buffers, m2 => Gc.And(Gc.And({c == Md.Cfg.on{us, m, 1n+b, r} : Md.Cfg}, {Mk.Step(c, most) == Su.Shut(Su.Short(us, most), Md.Cfg.on{ws, m2, b, r}) : Md.Cfg}),
    Gc.And(Gc.And(Tr.From(two, Full(us, most), d), S.Vars.cpu(ws, d1)), Gc.And(Gc.And(N.Turned(two, Full(us, most), Sees(us, m, r, most), ws, m2), N.Turned(two, Full(us, most), v, ws, u)), Gc.And(Sights(two, most, Full(us, most), Sees(us, m, r, most), v),
      {Turn.touches(Full(us, most), v) == Turn.touches(Full(us, most), Sees(us, m, r, most)) : T.Touches()}))))))))))

def Bulk.touches(+vs: Tr.Vs(), +v: Mm.Buffers) -> T.Touches():
  T.Code.touches(G.Group.turn(), 0, 0, 0, vs, v)

# The step of the model at a mark and the turn of the lane with the cells, both from the variables that the model takes there. ys: the own variables behind the turn
def Bulk.both(+two: Nat, +most: U32, +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers) -> Data:
  Hp.Ex(Tr.Vs(), us => Hp.Ex(Mm.Buffers, m => Hp.Ex(Nat, b => Hp.Ex(Md.Rest, r => Hp.Ex(Tr.Vs(), ws => Hp.Ex(Mm.Buffers, m2 => Gc.And(Gc.And({c == Md.Cfg.on{us, m, b, r} : Md.Cfg}, Gc.And({Mk.Cfg.mark(c) == True{} : Bool}, {Mk.Step(c, most) == Md.Cfg.on{Mk.Regs(us, ws), m2, b, Mk.Taken(r)} : Md.Cfg})),
    Gc.And(Gc.And(Tr.From(two, us, d), S.Vars.cpu(ws, d1)), Gc.And(Gc.And({Mk.Turn(us, m) == Some{Me.St{ws, m2}} : Maybe<&2, Me.St>}, {Mk.Turn(us, v) == Some{Me.St{ws, u}} : Maybe<&2, Me.St>}), Gc.And(Tr.Step(Tr.Act.bulk{d1, u}, two, d, v, d1, u, Nil{}),
      {Bulk.touches(List.append(&2, U32, us, Mk.Owns(Mk.Two(us))), v) == Bulk.touches(List.append(&2, U32, us, Mk.Owns(Mk.Two(us))), m) : T.Touches()}))))))))))

# The turn of the model at the front of a block, which is a turn of it as any other one, and the lane does its turn with the mark there: it jumps too, and writes nothing
def Front.both(+two: Nat, +most: U32, +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers) -> Data:
  Gc.And({Mk.Step(c, most) == Su.Step(c, most) : Md.Cfg}, Gc.And(Tr.Step(Tr.Act.bulk{d1, u}, two, d, v, d1, u, Nil{}), {u == v : Mm.Buffers}))

def Is.over(run: Maybe<&2, U32>) -> Bool:
  match run:
    case Some{0}:
      True{}
    case _:
      False{}

# the model c is at the end of a dispatch, and its machine asks for st
def Over(c: Md.Cfg, +st: U32) -> Data:
  match c:
    case Md.Cfg.on{+us, +m, _, _}:
      Gc.And({Is.over(Me.At(U32, us, Ma.Run(), 0)) == True{} : Bool}, S.Control.is(m, 0, st))
    case _:
      Empty

# The first turn of a dispatch is the one behind an answer: so a turn with no answer never writes the word 34 (G.Go.early)
def Heeds(+waits: Bool, c: Md.Cfg) -> Data:
  match c:
    case Md.Cfg.on{+us, _, _, r}:
      Gc.And(S.Vars.has(us, Ma.Next(), Bool.pick(U32, waits, 0, 1)), Gc.And(S.Vars.has(us, Ma.Run(), 1), {Su.is.none(Md.Rest.reqs(r)) == False{} : Bool}))
    case _:
      Empty

# behind a question for pages of the memory the model c, which has answered it, has as many of them as the lane. v, u: the lane before and behind the answer
def Fed(+most: U32, c: Md.Cfg, +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  match c:
    case Md.Cfg.on{_, +m, _, _}:
      Gc.Alt({Md.Has.host(most) == False{} : Bool}, Gc.Alt(Gc.And(S.Control.is(v, 3, 2), Untold(m, 38)), Hp.Ex(U32, p => Gc.And(Pages(m, 1, p), Pages(u, 1, p)))))
    case _:
      Empty

# with a host the model c1, one step behind c, has as many pages of the memory as c, or more
def Swells(+most: U32, c: Md.Cfg, c1: Md.Cfg) -> Data:
  match c c1:
    case Md.Cfg.on{_, +m, _, _} Md.Cfg.on{_, +m1, _, _}:
      Gc.Alt({Md.Has.host(most) == False{} : Bool}, Hp.Ex(U32, p => Hp.Ex(U32, q => Gc.And(Gc.And(Pages(m, 1, p), Pages(m1, 1, q)), {U32.is_le(p, q) == True{} : Bool}))))
    case _ _:
      Empty

# From the model c and the lane at d with v, to the model c2 and the lane at d2 with w. They meet at each place of the way. waits, last: whether an answer of the host waits at the start, and at the end
def Par(ss: Sides(), +two: Nat, +most: U32, +waits: Bool, +last: Bool, +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +c2: Md.Cfg, +d2: S.Cpu, +w: Mm.Buffers) -> Data:
  match ss:
    case Nil{}:
      Gc.And(Meets(two, most, waits, c, d, v), Gc.And({last == waits : Bool}, Gc.And({c2 == c : Md.Cfg}, Gc.And({d2 == d : S.Cpu}, {w == v : Mm.Buffers}))))
    case Con{Side.turn{}, rest}:
      Gc.And(Meets(two, most, waits, c, d, v), Hp.Ex(S.Cpu, d1 => Hp.Ex(Mm.Buffers, u => Gc.And(Gc.And(Gc.And(Turn.both(two, most, c, d, v, d1, u), Heeds(waits, c)), Swells(most, c, Mk.Step(c, most))), Par(rest, two, most, False{}, last, Mk.Step(c, most), d1, u, c2, d2, w)))))
    case Con{Side.bulk{+d1, +u}, rest}:
      Gc.And(Meets(two, most, waits, c, d, v), Gc.And(Gc.And(Bulk.both(two, most, c, d, v, d1, u), Swells(most, c, Mk.Step(c, most))), Par(rest, two, most, False{}, last, Mk.Step(c, most), d1, u, c2, d2, w)))
    case Con{Side.front{+d1, +u}, rest}:
      Gc.And(Meets(two, most, waits, c, d, v), Gc.And(Gc.And(Front.both(two, most, c, d, v, d1, u), Swells(most, c, Mk.Step(c, most))), Par(rest, two, most, False{}, last, Mk.Step(c, most), d1, u, c2, d2, w)))
    case Con{Side.end{}, rest}:
      Gc.And(Meets(two, most, waits, c, d, v), Gc.And(Gc.And(Over(c, 0), Gc.And({waits == False{} : Bool}, Swells(most, c, Mk.Step(c, most)))), Par(rest, two, most, waits, last, Mk.Step(c, most), d, v, c2, d2, w)))
    case Con{Side.ask{+u, +lots}, rest}:
      Gc.And(Meets(two, most, waits, c, d, v), Gc.And(Gc.And(Over(c, 4), S.Control.is(v, 0, 4)), Gc.And(Gc.And(Gc.And(N.Break.puts(v, u, two), Gc.And(Lots(lots, most, v, u), Fed(most, Mk.Step(c, most), v, u))), Swells(most, c, Mk.Step(c, most))), Par(rest, two, most, True{}, last, Mk.Step(c, most), d, u, c2, d2, w))))
    case Con{Side.rest{+u}, rest}:
      Gc.And(Meets(two, most, waits, c, d, v), Gc.And(S.Control.is(v, 0, 0), Gc.And(N.Break.puts(v, u, two), Par(rest, two, most, waits, last, c, d, u, c2, d2, w))))

# The law
# -------

# The model at d in a dispatch with one turn to go, which is not its first one: so it may not read an answer of the host. More dispatches: those of ts, and then others with one turn each. xs: the inputs, which no lane takes; when ts is
# empty they say how many pages the memory gets when the program looks (Su.Goal). m: the buffers of the lane (Begin)
def From(+d: S.Cpu, +two: Nat, +m: Mm.Buffers, +ts: Su.Rounds(), +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes()) -> Md.Cfg:
  Md.Cfg.on{S.Vars.put(S.Vars.put(S.Cpu.vars(d, Gr.U(two)), Ma.Run(), 1), Ma.Next(), 1), m, 1n, Md.Rest{ts, gs, xs, qs}}

# The model starts with the buffers of the lane, as if the program had asked for no other module (the word 1): a dispatch of the model reads that word, and no turn of a lane does. Behind the end of the memory and of the arrays, where no program reads, there is what the lane finds there when they have got longer
def Begin(+v: Mm.Buffers, +m: Mm.Buffers) -> Data:
  Gc.And({Mm.Buffers.at(m, 0) == Mm.Buffers.at(Sv.Spirv.with_control(v, 1, 0), 0) : Maybe<&2, Mm.Buffer>}, Gc.And({Mm.Buffers.at(m, 3) == Mm.Buffers.at(v, 3) : Maybe<&2, Mm.Buffer>}, Gc.And(Gc.And(Size.same(v, m, 1), N.Longer(v, m, 1)), Gc.And(Size.same(v, m, 2), N.Longer(v, m, 2)))))

# the memory has whole pages, and so have the arrays where a host may give more of them: a question for pages counts in pages
def Paged.at(host: Bool, +v: Mm.Buffers) -> Data:
  match host:
    case True{}:
      Gc.And(Hp.Ex(U32, p => Pages(v, 1, p)), Hp.Ex(U32, p => Pages(v, 2, p)))
    case False{}:
      Gc.And(Hp.Ex(U32, p => Pages(v, 1, p)), Hp.Ex(U32, n => {W.Size(v, 2) == Some{n} : Maybe<&2, U32>}))

# and the words of a slice have numbers
def Paged(+host: Bool, +two: Nat, +v: Mm.Buffers) -> Data:
  Gc.And({Nm.fits(Nu.n32(), Sl.Slice.size(two)) == True{} : Bool}, Paged.at(host, v))

# where the way starts: the program has asked for nothing, and the code says in its word 4 how large the frames are. Lo.Big: control has more than 127 words
def Starts(+two: Nat, +most: U32, +v: Mm.Buffers) -> Data:
  Gc.And(Gc.And(S.Control.is(v, 0, 0), Gc.And(Lo.Big(v), {Me.Read(v, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>})), Gc.And(Paged(Md.Has.host(most), two, v), Alike(two, most, False{}, v, v)))

def Is.end(c: Md.Cfg) -> Bool:
  match c:
    case Md.Cfg.end{_}:
      True{}
    case _:
      False{}

# The first k steps of the model from a on are the way as of the lane, and behind it the lane goes on with j more of them, from an act as group says (First): with i, or with fewer when the next one ends the run, or when the machine says a request (3), which is no step of a lane
def Goes.on(+group: Bool, +k: Nat, +i: Nat, +a: Md.Cfg, +two: Nat, +most: U32, +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers) -> Data:
  Hp.Ex(Sides(), ss => Hp.Ex(Bool, last => Gc.And(Gc.And({Lane.acts(ss) == as : Tr.Acts()}, {Model.steps(ss) == k : Nat}), Gc.And(Par(ss, two, most, False{}, last, a, d, v, Mk.Steps(k, a, most), d2, w),
    Hp.Ex(Sides(), bs => Hp.Ex(Nat, j => Hp.Ex(Bool, b => Hp.Ex(S.Cpu, d3 => Hp.Ex(Mm.Buffers, u => Gc.And(Gc.And({Model.steps(bs) == j : Nat}, Gc.And(Quiet(bs), First(group, bs, two, d2, w))), Gc.And(Par(bs, two, most, last, b, Mk.Steps(k, a, most), d2, w, Mk.Steps(Nat.add(k, j), a, most), d3, u),
      Gc.And(Hosted(List.append(&2, Tr.Act, as, Lane.acts(bs)), False{}, most, two, d, v), Gc.Alt({j == i : Nat}, Gc.And(Gc.Lt(j, i), Gc.Alt({Is.end(Mk.Steps(1n+Nat.add(k, j), a, most)) == True{} : Bool}, Over(Mk.Steps(Nat.add(k, j), a, most), 3))))))))))))))))

# LAW, proven in ./lanes_follow_law.bend. x: the requests that the program has said, at least one. As long as no step of the model goes bad under a rule q: that is what Link/proofs shows, for each choice of ts, gs and xs. These and k depend on the way of the lane
# only, and not on i: so the number of steps to the next call may be found for them. The way itself is i = 0. most: Host.of the lane, or any other number but that of a plain host: such a host gives no pages unasked, and a lane
# that is alone needs no such law
def Follow.law() -> Type:
  @+two: Nat -> @+most: U32 -> @+d: S.Cpu -> @+v: Mm.Buffers -> @+as: Tr.Acts() -> @+d2: S.Cpu -> @+w: Mm.Buffers -> @+hs: N.Halfs() -> @+x: List<&2, Word(8n)> -> @+qs: Md.Bytes() ->
    {U32.to_nat(Gr.U(two)) == two : Nat} -> {Md.Plain(most) == False{} : Bool} -> Starts(two, most, v) -> Tr.Track(as, two, d, v, d2, w, hs) -> Hosted(as, False{}, most, two, d, v) -> @+group: Bool ->
      Sigma<&2, &1, Nat, k => Sigma<&2, &1, Su.Rounds(), ts => Sigma<&2, &1, List<&2, Maybe<&2, Nat>>, gs => Sigma<&2, &1, Md.Bytes(), xs => Sigma<&2, &1, Mm.Buffers, m => Begin(v, m) &
        @+q: Qr.Rule -> @+i: Nat -> {Tu.is_bad(Qr.Steps(q, Nat.add(k, i), From(d, two, m, ts, gs, xs, Con{x, qs}), most)) == False{} : Bool} ->
          Goes.on(group, k, i, From(d, two, m, ts, gs, xs, Con{x, qs}), two, most, as, d, v, d2, w)>>>>>
