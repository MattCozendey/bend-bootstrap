import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/rule.bend as Qr
import ../../Machine/proofs/host/sure.bend as Su
import ../../Machine/proofs/host/turns.bend as Tu
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_track.bend as Tr

# The steps of a lane and those of the host model, side by side
# =============================================================
#
# Follow.law: for each way of a lane (Tr.Track) there are rounds, answers of the host and pages that nobody asked for, so that the guarded steps of ../../Machine/proofs/host/sure.bend go side by side with it (Par), and behind it
# the lane can go on as the model does. What Link/proofs shows of those steps, for each choice, holds then of the way that the lane really had.
#
# The two states are not the same. In the lane, words of control have other numbers that the program does not read, a buffer may be longer, because other lanes asked for more of it, and the memory may have pages of which
# the program has not looked yet: the model gives them when it looks.
#
# A way with marks (Tr.Act.bulk) is no way of this law: cut it there. Each part starts again with a model of its own, from the buffers of the lane.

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

# the program asked for y more pages of the buffer b, which has p. Now there are q: p, or at least p + y, and no more than Md.Cap(most). The answer is in the words 4 and 5, and in the word that counts the pages of b
# (Owner.start of ../../Machine/group.bend)
def Granted(+most: U32, +v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Hp.Ex(U32, b => Hp.Ex(U32, y => Hp.Ex(U32, p => Hp.Ex(U32, q => Gc.And(Gc.And(Gc.Alt({b == 1 : U32}, {b == 2 : U32}), Gc.And(S.Control.is(v, 3, b), S.Control.is(v, 4, y))),
    Gc.And(Gc.And(Pages(v, b, p), Pages(w, b, q)), Gc.And(Gc.And(S.Control.is(w, 4, q), Gc.And(S.Control.is(w, 5, 0), S.Control.is(w, Count(b), q))),
      Gc.And({U32.is_le(q, Md.Cap(most)) == True{} : Bool}, Gc.Alt({p == q : U32}, Gc.Le(Nat.add(U32.to_nat(p), U32.to_nat(y)), U32.to_nat(q)))))))))))

# What the host puts, beside N.Break.puts. A lane with a host: when the program asked, Granted. The memory may get longer although it did not ask, and then the word 34 has how many pages there are. The arrays get longer only when it
# asked for them. A lane without a host gets the answer 0, and its counts stay
def Answers(host: Bool, +most: U32, +v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  match host:
    case True{}:
      Gc.And(Gc.Alt(S.Control.is(v, 0, 0), Granted(most, v, w)), Gc.And(Gc.Alt(Gc.And(S.Control.is(v, 0, 4), S.Control.is(v, 3, 2)), Gc.And(Size.same(v, w, 2), Word.same(v, w, 38))),
        Hp.Ex(U32, p => Hp.Ex(U32, q => Gc.And(Gc.And(Pages(v, 1, p), Pages(w, 1, q)), Gc.Alt(Gc.And({p == q : U32}, Gc.Alt(Word.same(v, w, 34), S.Control.is(w, 34, q))), Gc.And(S.Control.is(w, 34, q), Gc.And({U32.is_le(p, q) == True{} : Bool}, {U32.is_le(q, Md.Cap(most)) == True{} : Bool}))))))))
    case False{}:
      Gc.And(Gc.Alt(S.Control.is(v, 0, 0), Gc.And(S.Control.is(w, 4, 0), S.Control.is(w, 5, 0))), Gc.And(Word.same(v, w, 34), Word.same(v, w, 38)))

# The host of the lane l: only the first lane has one
def Host.of(l: Nat) -> U32:
  match l:
    case 0n:
      Md.Unasked()
    case 1n+_:
      65536

# as is a way without marks, and what the host puts on it is what a host puts: an answer stays until the program has read it (N.Break.next; waits: whether there is one)
def Hosted(as: Tr.Acts(), +waits: Bool, +most: U32, +two: Nat, +d: S.Cpu, +v: Mm.Buffers) -> Data:
  match as:
    case Nil{}:
      Unit
    case Con{Tr.Act.host{+w}, rest}:
      Hp.Ex(Bool, b => Gc.And(Gc.And(N.Break.next(waits, v, w, b), Answers(Md.Has.host(most), most, v, w)), Hosted(rest, b, most, two, d, w)))
    case Con{Tr.Act.turn{}, rest}:
      Hp.Ex(S.Cpu, d1 => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), gs => Gc.And(Tr.Step(Tr.Act.turn{}, two, d, v, d1, u, gs), Hosted(rest, False{}, most, two, d1, u)))))
    case Con{Tr.Act.bulk{_, _}, _}:
      Empty

# Two states that a program does not tell apart
# ---------------------------------------------

# The words of control that may differ. Those that the program never reads; the word 34, of which Pages.like speaks; and the question and its answer: the word 3 when the program did not just ask, the words 4 and 5 when no answer
# waits either
def Free(i: U32, +asked: Bool, +waits: Bool) -> Bool:
  match i:
    case 1: True{}
    case 2: True{}
    case 3: Bool.not(asked)
    case 4: Bool.not(asked || waits)
    case 5: Bool.not(asked || waits)
    case 6: True{}
    case 7: True{}
    case 8: True{}
    case 9: True{}
    case 10: True{}
    case 34: True{}
    case 46: True{}
    case 47: True{}
    case 48: True{}
    case 49: True{}
    case _: False{}

def Words.like(n: Nat, +asked: Bool, +waits: Bool, +m: Mm.Buffers, +v: Mm.Buffers) -> Data:
  match n:
    case 0n:
      Unit
    case 1n++p:
      Gc.And(Gc.Alt({Free(Gr.U(p), asked, waits) == True{} : Bool}, Word.same(m, v, Gr.U(p))), Words.like(p, asked, waits, m, v))

# With a host, the lane has no fewer pages of the memory than the model, and its word 34 says how many, or it is the one of the model: so a program that finds the number of its pages in the model finds that of the lane after the
# model gave as many. The arrays have as many pages in both. Without a host the word 34 is the same
def Pages.like(host: Bool, +m: Mm.Buffers, +v: Mm.Buffers) -> Data:
  match host:
    case True{}:
      Gc.And(Size.same(m, v, 2), Hp.Ex(U32, p => Hp.Ex(U32, q => Gc.And({U32.is_le(p, q) == True{} : Bool}, Gc.And(Gc.And(Pages(m, 1, p), Pages(v, 1, q)), Gc.Alt(S.Control.is(v, 34, q), Gc.And({p == q : U32}, Word.same(m, v, 34))))))))
    case False{}:
      Word.same(m, v, 34)

# the program just asked for something
def Asked(+v: Mm.Buffers) -> Bool:
  Bool.not(U32.is_eq(Sv.Spirv.control(v, 0), 0))

# m are buffers of the model and v those of the lane. waits: whether an answer of the host waits
def Alike(+two: Nat, +most: U32, +waits: Bool, +m: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Gc.And({W.Size(m, 0) == Some{Gr.U(Sl.Slice.size(two))} : Maybe<&2, U32>}, Gc.And(Words.like(Sl.Slice.size(two), Asked(v), waits, m, v), Gc.And(Pages.like(Md.Has.host(most), m, v),
    Gc.And(N.Longer(m, v, 1), Gc.And(N.Longer(m, v, 2), {Mm.Buffers.at(v, 3) == Mm.Buffers.at(m, 3) : Maybe<&2, Mm.Buffer>})))))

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
#   end    the model ends a dispatch and starts the next one, and the machine asks nothing: the lane does nothing
#   ask    the model ends a dispatch in which the machine asked for pages, and answers: the host of the lane puts w
#   rest   the host of the lane puts w although the machine asks nothing: the model does nothing
type Side is Data:
  Side.turn{}
  Side.end{}
  Side.ask{w: Mm.Buffers}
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
    case Con{Side.end{}, rest}:
      Lane.acts(rest)
    case Con{Side.ask{+w}, rest}:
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

# the host puts something only when the machine asks
def Quiet(ss: Sides()) -> Data:
  match ss:
    case Nil{}:
      Unit
    case Con{Side.rest{_}, _}:
      Empty
    case Con{_, rest}:
      Quiet(rest)

def Turn.touches(+vs: Tr.Vs(), +v: Mm.Buffers) -> T.Touches():
  T.Code.touches(Ma.Turn(), 0, 0, 0, vs, v)

# The turn of the model c with the variables us, which gives the variables ws and the buffers m2, and the one of the lane from v to d1 and u. The model does it on its buffers with the pages that come before it (Su.Turn.sees). Both
# turns start with the same variables, touch the same words and give the same variables: so their forks are the same too (N.Turn.half looks at no buffer)
def Turn.both(+two: Nat, +most: U32, +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers) -> Data:
  Hp.Ex(Tr.Vs(), us => Hp.Ex(Mm.Buffers, m => Hp.Ex(Nat, b => Hp.Ex(Md.Rest, r => Hp.Ex(Tr.Vs(), ws => Hp.Ex(Mm.Buffers, m2 => Gc.And(Gc.And({c == Md.Cfg.on{us, m, 1n+b, r} : Md.Cfg}, {Su.Step(c, most) == Md.Cfg.on{ws, m2, b, r} : Md.Cfg}),
    Gc.And(Gc.And(Tr.From(two, us, d), S.Vars.cpu(ws, d1)), Gc.And(Gc.And(N.Turned(us, Su.Turn.sees(us, m, r, most), ws, m2), N.Turned(us, v, ws, u)), Gc.And(Alike(two, most, False{}, Su.Turn.sees(us, m, r, most), v),
      {Turn.touches(us, v) == Turn.touches(us, Su.Turn.sees(us, m, r, most)) : T.Touches()}))))))))))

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

# From the model c and the lane at d with v, to the model c2 and the lane at d2 with w. They meet at each place of the way. waits, last: whether an answer of the host waits at the start, and at the end
def Par(ss: Sides(), +two: Nat, +most: U32, +waits: Bool, +last: Bool, +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +c2: Md.Cfg, +d2: S.Cpu, +w: Mm.Buffers) -> Data:
  match ss:
    case Nil{}:
      Gc.And(Meets(two, most, waits, c, d, v), Gc.And({last == waits : Bool}, Gc.And({c2 == c : Md.Cfg}, Gc.And({d2 == d : S.Cpu}, {w == v : Mm.Buffers}))))
    case Con{Side.turn{}, rest}:
      Gc.And(Meets(two, most, waits, c, d, v), Hp.Ex(S.Cpu, d1 => Hp.Ex(Mm.Buffers, u => Gc.And(Turn.both(two, most, c, d, v, d1, u), Par(rest, two, most, False{}, last, Su.Step(c, most), d1, u, c2, d2, w)))))
    case Con{Side.end{}, rest}:
      Gc.And(Meets(two, most, waits, c, d, v), Gc.And(Over(c, 0), Par(rest, two, most, waits, last, Su.Step(c, most), d, v, c2, d2, w)))
    case Con{Side.ask{+u}, rest}:
      Gc.And(Meets(two, most, waits, c, d, v), Gc.And(Gc.And(Over(c, 4), S.Control.is(v, 0, 4)), Gc.And(N.Break.puts(v, u, two), Par(rest, two, most, True{}, last, Su.Step(c, most), d, u, c2, d2, w))))
    case Con{Side.rest{+u}, rest}:
      Gc.And(Meets(two, most, waits, c, d, v), Gc.And(S.Control.is(v, 0, 0), Gc.And(N.Break.puts(v, u, two), Par(rest, two, most, waits, last, c, d, u, c2, d2, w))))

# The law
# -------

# The model at d in a dispatch with one turn to go, which is not its first one: so it may not read an answer of the host. More dispatches: those of ts, and then others with one turn each. xs: the inputs, which no lane takes; when ts is
# empty their number is how many pages the memory gets when the program looks (Su.Gift)
def From(+d: S.Cpu, +two: Nat, +v: Mm.Buffers, +ts: Su.Rounds(), +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes()) -> Md.Cfg:
  Md.Cfg.on{S.Vars.put(S.Vars.put(S.Cpu.vars(d, Gr.U(two)), Ma.Run(), 1), Ma.Next(), 1), v, 1n, Md.Rest{ts, gs, xs, qs}}

# where the way starts: the program has asked for nothing
def Starts(+two: Nat, +most: U32, +v: Mm.Buffers) -> Data:
  Gc.And(S.Control.is(v, 0, 0), Alike(two, most, False{}, v, v))

def Is.end(c: Md.Cfg) -> Bool:
  match c:
    case Md.Cfg.end{_}:
      True{}
    case _:
      False{}

# The first k steps of the model from a on are the way as of the lane, and behind it the lane goes on with j more of them: with i, or with fewer when the next one ends the run
def Goes.on(+k: Nat, +i: Nat, +a: Md.Cfg, +two: Nat, +most: U32, +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers) -> Data:
  Hp.Ex(Sides(), ss => Hp.Ex(Bool, last => Gc.And(Gc.And({Lane.acts(ss) == as : Tr.Acts()}, {Model.steps(ss) == k : Nat}), Gc.And(Par(ss, two, most, False{}, last, a, d, v, Su.Steps(k, a, most), d2, w),
    Hp.Ex(Sides(), bs => Hp.Ex(Nat, j => Hp.Ex(Bool, b => Hp.Ex(S.Cpu, d3 => Hp.Ex(Mm.Buffers, u => Gc.And(Gc.And({Model.steps(bs) == j : Nat}, Quiet(bs)), Gc.And(Par(bs, two, most, last, b, Su.Steps(k, a, most), d2, w, Su.Steps(Nat.add(k, j), a, most), d3, u),
      Gc.And(Hosted(List.append(&2, Tr.Act, as, Lane.acts(bs)), False{}, most, two, d, v), Gc.Alt({j == i : Nat}, Gc.And(Gc.Lt(j, i), {Is.end(Su.Steps(1n+Nat.add(k, j), a, most)) == True{} : Bool}))))))))))))))

# LAW, open. x: the requests that the program has said, at least one. As long as no step of the model goes bad under a rule q: that is what Link/proofs shows, for each choice of ts, gs and xs. These and k depend on the way of the lane
# only, and not on i: so the number of steps to the next call may be found for them. The way itself is i = 0. most: Host.of the lane, or any other number but that of a plain host: such a host gives no pages unasked, and a lane
# that is alone needs no such law
def Follow.law() -> Type:
  @+two: Nat -> @+most: U32 -> @+d: S.Cpu -> @+v: Mm.Buffers -> @+as: Tr.Acts() -> @+d2: S.Cpu -> @+w: Mm.Buffers -> @+hs: N.Halfs() -> @+x: List<&2, Word(8n)> -> @+qs: Md.Bytes() ->
    {Md.Plain(most) == False{} : Bool} -> Starts(two, most, v) -> Tr.Track(as, two, d, v, d2, w, hs) -> Hosted(as, False{}, most, two, d, v) ->
      Sigma<&2, &1, Nat, k => Sigma<&2, &1, Su.Rounds(), ts => Sigma<&2, &1, List<&2, Maybe<&2, Nat>>, gs => Sigma<&2, &1, Md.Bytes(), xs =>
        @+q: Qr.Rule -> @+i: Nat -> {Tu.is_bad(Qr.Steps(q, Nat.add(k, i), From(d, two, v, ts, gs, xs, Con{x, qs}), most)) == False{} : Bool} ->
          Goes.on(k, i, From(d, two, v, ts, gs, xs, Con{x, qs}), two, most, as, d, v, d2, w)>>>>
