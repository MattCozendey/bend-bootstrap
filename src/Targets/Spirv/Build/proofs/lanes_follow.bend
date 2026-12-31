import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/sure.bend as Su
import ../../Machine/proofs/host/turns.bend as Tu
import ./lanes_state.bend as S
import ./lanes_now.bend as N

# The steps of a lane are steps of the host model
# ===============================================
#
# Follow.law: for each walk of a lane there are turns for the dispatches, answers of the host and pages that nobody asked for, so that the guarded steps of ../../Machine/proofs/host/sure.bend are this walk. What
# Link/proofs shows of those steps, for each choice, holds then of the walk that the lane really had.
#
# The two states are not the same. In the lane, words of control have other numbers that the program does not read, a buffer may be longer, because other lanes asked for more of it, and the memory may have pages of which
# the program has not looked yet: the model gives them when it looks.

# The walk
# --------

# the buffer b has p pages
def Pages(+v: Mm.Buffers, +b: U32, +p: U32) -> Data:
  Gc.And({U32.is_lt(p, 65536) == True{} : Bool}, {W.Size(v, b) == Some{U32.mul(p, 16384)} : Maybe<&2, U32>})

# What the host puts, beside N.Break.puts. A lane with a host: when the program asked for y more pages of the buffer b, which has p, there are now q: p, or at least p + y, and no more than Md.Cap(most). And when the memory got longer,
# the word 34 says how many pages it has, whoever asked (Owner.start of ../../Machine/group.bend). A lane without one gets the answer 0
def Answers(host: Bool, +most: U32, +v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  match host:
    case True{}:
      Gc.And(Gc.Alt(S.Control.is(v, 0, 0), Hp.Ex(U32, b => Hp.Ex(U32, y => Hp.Ex(U32, p => Hp.Ex(U32, q => Gc.And(Gc.And(Gc.Alt({b == 1 : U32}, {b == 2 : U32}), Gc.And(S.Control.is(v, 3, b), S.Control.is(v, 4, y))),
        Gc.And(Gc.And(Pages(v, b, p), Gc.And(Pages(w, b, q), S.Control.is(w, 4, q))), Gc.And({U32.is_le(q, Md.Cap(most)) == True{} : Bool}, Gc.Alt({p == q : U32}, Gc.Le(Nat.add(U32.to_nat(p), U32.to_nat(y)), U32.to_nat(q))))))))))),
        Hp.Ex(U32, p => Hp.Ex(U32, q => Gc.And(Gc.And(Pages(v, 1, p), Pages(w, 1, q)), Gc.Alt({p == q : U32}, Gc.And(S.Control.is(w, 34, q), Gc.And({U32.is_le(p, q) == True{} : Bool}, {U32.is_le(q, Md.Cap(most)) == True{} : Bool})))))))
    case False{}:
      Gc.Alt(S.Control.is(v, 0, 0), S.Control.is(w, 4, 0))

# as N.Steps.go, without a turn that has a mark, and with Answers: j steps from vs and v to us and w. waits: whether an answer of the host waits at the start, last: at the end
def Goes(j: Nat, +most: U32, +waits: Bool, +last: Bool, +two: Nat, +vs: List<&2, U32>, +v: Mm.Buffers, +us: List<&2, U32>, +w: Mm.Buffers) -> Data:
  match j:
    case 0n:
      Gc.And({us == vs : List<&2, U32>}, Gc.And({w == v : Mm.Buffers}, {last == waits : Bool}))
    case 1n+k:
      Gc.Alt(Hp.Ex(List<&2, U32>, xs => Hp.Ex(Mm.Buffers, u => Gc.And(N.Turned(vs, v, xs, u), Goes(k, most, False{}, last, two, xs, u, us, w)))),
        Hp.Ex(Mm.Buffers, u => Hp.Ex(Bool, b => Gc.And(Gc.And(N.Break.puts(v, u, two), Gc.And(N.Break.next(waits, v, u, b), Answers(Md.Has.host(most), most, v, u))), Goes(k, most, b, last, two, vs, u, us, w)))))

# Two states that a program does not tell apart
# ---------------------------------------------

# the words of control that differ without harm: the program reads none of them. The words 3 to 5 are not here: known says of them
def Free(+i: U32) -> Bool:
  match i:
    case 1: True{}
    case 2: True{}
    case 6: True{}
    case 7: True{}
    case 8: True{}
    case 9: True{}
    case 10: True{}
    case 46: True{}
    case 47: True{}
    case 48: True{}
    case 49: True{}
    case _: False{}

def Same.word(+m: Mm.Buffers, +v: Mm.Buffers, +i: U32) -> Data:
  {Me.Read(v, 0, i) == Me.Read(m, 0, i) : Maybe<&2, U32>}

# i: a word of control. known: whether the words 3 to 5 are the same, since an answer waits or the program just asked
def Word.like(+known: Bool, +m: Mm.Buffers, +v: Mm.Buffers, +i: U32) -> Data:
  Gc.Alt({Free(i) || (Bool.not(known) && U32.is_lt(2, i) && U32.is_lt(i, 6)) || U32.is_eq(i, 34) == True{} : Bool}, Same.word(m, v, i))

def Words.like(n: Nat, +known: Bool, +m: Mm.Buffers, +v: Mm.Buffers) -> Data:
  match n:
    case 0n:
      Unit
    case 1n++p:
      Gc.And(Word.like(known, m, v, Gr.U(p)), Words.like(p, known, m, v))

# With a host, the lane has no fewer pages of the memory than the model, and its word 34 says how many, or it is the one of the model: so a program that finds the number of its pages in the model finds that of the lane after the
# model gave as many. Without a host the word is the same
def Pages.like(host: Bool, +m: Mm.Buffers, +v: Mm.Buffers) -> Data:
  match host:
    case True{}:
      Hp.Ex(U32, p => Hp.Ex(U32, q => Gc.And({U32.is_le(p, q) == True{} : Bool}, Gc.And(Gc.And(Pages(m, 1, p), Pages(v, 1, q)), Gc.Alt(S.Control.is(v, 34, q), Same.word(m, v, 34))))))
    case False{}:
      Same.word(m, v, 34)

# m is a state of the model and v one of the lane
def Alike(+two: Nat, +host: Bool, +known: Bool, +m: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Gc.And({W.Size(m, 0) == Some{Gr.U(Sl.Slice.size(two))} : Maybe<&2, U32>}, Gc.And(Words.like(Sl.Slice.size(two), known, m, v), Gc.And(Pages.like(host, m, v),
    Gc.And(N.Longer(m, v, 1), Gc.And(N.Longer(m, v, 2), {Mm.Buffers.at(v, 3) == Mm.Buffers.at(m, 3) : Maybe<&2, Mm.Buffer>})))))

# the program just asked for something, so its words are the same in both
def Asked(+v: Mm.Buffers) -> Bool:
  Bool.not(U32.is_eq(Sv.Spirv.control(v, 0), 0))

# at the machine d
def Meets(+two: Nat, +host: Bool, +waits: Bool, +vs: List<&2, U32>, +v: Mm.Buffers, c: Md.Cfg) -> Data:
  match c:
    case Md.Cfg.on{+us, +m, _, _}:
      Hp.Ex(S.Cpu, d => Gc.And(S.Vars.cpu(vs, d), Gc.And(S.Vars.cpu(us, d), Alike(two, host, waits || Asked(v), m, v))))
    case _:
      Empty

# The law
# -------

# the variables of the machine c in a dispatch that has left + 1 turns to go
def Running(+c: S.Cpu, +two: Nat, +left: Nat) -> List<&2, U32>:
  S.Vars.put(S.Vars.put(S.Cpu.vars(c, Gr.U(two)), Ma.Run(), 1), Ma.Left(), U32.from_nat(left))

def From(+c: S.Cpu, +two: Nat, +v: Mm.Buffers, +left: Nat, +ts: Su.Rounds(), +gs: List<&2, Maybe<&2, Nat>>, +qs: Md.Bytes()) -> Md.Cfg:
  Md.Cfg.on{Running(c, two, left), v, 1n+left, Md.Rest{ts, gs, Nil{}, qs}}

# the lane is at us and w, i steps after it was at vs and v, on its way of j steps
def Between(+i: Nat, +j: Nat, +most: U32, +two: Nat, +last: Bool, +vs: List<&2, U32>, +v: Mm.Buffers, +ends: List<&2, U32>, +w: Mm.Buffers, +us: List<&2, U32>, +u: Mm.Buffers, +b: Bool) -> Data:
  Hp.Ex(Nat, n => Gc.And({Nat.add(i, n) == j : Nat}, Gc.And(Goes(i, most, False{}, b, two, vs, v, us, u), Goes(n, most, b, last, two, us, u, ends, w))))

# after k steps of the model from a on, it meets the lane at the end of its way; and after each fewer steps, somewhere on the way
def Follows(+k: Nat, +a: Md.Cfg, +most: U32, +j: Nat, +two: Nat, +last: Bool, +vs: List<&2, U32>, +v: Mm.Buffers, +ends: List<&2, U32>, +w: Mm.Buffers) -> Type:
  Meets(two, Md.Has.host(most), last, ends, w, Su.Steps(k, a, most)) &
    (@+h: Nat -> Gc.Le(h, k) -> Hp.Ex(Nat, i => Hp.Ex(List<&2, U32>, us => Hp.Ex(Mm.Buffers, u => Hp.Ex(Bool, b => Gc.And(Between(i, j, most, two, last, vs, v, ends, w, us, u, b), Meets(two, Md.Has.host(most), b, us, u, Su.Steps(h, a, most))))))))

# where the walk starts: the program has asked for nothing
def Starts(+two: Nat, +most: U32, +v: Mm.Buffers) -> Data:
  Gc.And(S.Control.is(v, 0, 0), Alike(two, Md.Has.host(most), True{}, v, v))

# LAW, open. x: the requests that the program has said, at least one. The walk of a lane is steps of the model, for some turns left, rounds and answers, as long as no step of the model goes bad: that is what Link/proofs shows,
# for each choice. most: Md.Unasked() for the first lane, and a number without a host for each other. Not a plain host: that one gives no pages unasked, and a lane that is alone needs no such law
def Follow.law() -> Type:
  @+two: Nat -> @+most: U32 -> @+c: S.Cpu -> @+v: Mm.Buffers -> @+j: Nat -> @+last: Bool -> @+us: List<&2, U32> -> @+w: Mm.Buffers -> @+x: List<&2, Word(8n)> -> @+qs: Md.Bytes() ->
    {Md.Plain(most) == False{} : Bool} -> Starts(two, most, v) -> Goes(j, most, False{}, last, two, S.Cpu.vars(c, Gr.U(two)), v, us, w) ->
      Sigma<&2, &1, Nat, k => Sigma<&2, &1, Nat, left => Sigma<&2, &1, Su.Rounds(), ts => Sigma<&2, &1, List<&2, Maybe<&2, Nat>>, gs =>
        {Tu.is_bad(Su.Steps(k, From(c, two, v, left, ts, gs, Con{x, qs}), most)) == False{} : Bool} -> Follows(k, From(c, two, v, left, ts, gs, Con{x, qs}), most, j, two, last, S.Cpu.vars(c, Gr.U(two)), v, us, w)>>>>
