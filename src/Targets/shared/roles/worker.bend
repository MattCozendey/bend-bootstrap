import Base
import ../../../Compiler/shared.bend as Cfg
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Flow/impl.bend as Fl
import ../../../Compiler/Flow/spec.bend as Fs
import ../../../Compiler/Select/impl.bend as Sl
import ../../../Program/impl.bend as Pg
import ../../../Compiler/Runtime/impl.bend as Rt
import ../../../Compiler/Runtime/program.bend as Rup
import ./names.bend as Nm
import ./codec.bend as Cd
import ./block.bend as Bl
import ./cut.bend as Cu
import ./slots.bend as Ss
import ./commands.bend as Cm
import ./message.bend as Ms
import ./collect.bend as Co
import ./main.bend as Ma
import ./pays.bend as Py

# The helper
# ==========
#
# A program that runs calls which the main of a pair offers. A call comes as the frame F that
# waits in main, and runs as a turn of the function that is the cut of F (cut.bend). The end of this
# turn is the value of the call.
#
# While calls run, Reg.next is the list of the calls that are done. Between two steps it is the
# call that did not come to its end, as a cell with a function and its words, or nil. All that is
# done goes over at the end of the step.

# the free choice
# ---------------

# how many calls one message can answer
def Done.most() -> Nat:
  64n

# how many collections a step can have while no call is done. Two at least: the first one can be
# the one that the last step ended at, and then nothing ran yet. Many, since a helper whose step ended
# stands still until the step of main ends
def Turns.most() -> Nat:
  1024n

# the most words of a value
def Value.words() -> Nat:
  8192n

# Places
# ------
#
# Words of the memory with numbers, which no function of the runtime uses.

# the ticket of the call that runs, and whether there is one: 1 or 0
def Ticket.at() -> Nat:
  32n

def Busy.at() -> Nat:
  33n

# how many calls are done, and how many collections there were, both in this step
def Done.at() -> Nat:
  34n

def Turns.at() -> Nat:
  35n

# the first and the last call that waits: 0 when there is none, or 1 more than its ticket
def First.at() -> Nat:
  36n

def Last.at() -> Nat:
  37n

# how many words the call that runs made: those up to the last collection, and those that end at Reg.hp
# and start at this address
def Made.at() -> Nat:
  38n

def Base.at() -> Nat:
  39n

# Frames
# ------

# a frame function with a cut: its number for both sides, and the first word of a cell of the cut with its values, or
# the cut itself when there is none
type Part is Data:
  Part{n: U32, w: Nt.Wd}

# those whose number has the bit, or those that do not
def Parts.with(ps: List<&2, Part>, +bit: U32, +set: Bool) -> List<&2, Part>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{Part{+n, w}, rest}:
      +more = Parts.with(rest, bit, set)
      Bool.pick(List<&2, Part>, Bool.xor(U32.is_eq(U32.and(n, bit), 0), set), Con{Part{n, w}, more}, more)

# there is no such part: a pointer, which can be told from a header. No test for none takes a header
def Part.none() -> Nt.Wd:
  Nt.Wd.ptr{Nt.Cell.frame{}, False{}, Rt.Bottom.frame(), False{}}

# how many values come after the word w in its cell
def Part.args(w: Nt.Wd) -> Nat:
  match w:
    case Nt.Wd.hdr{1n+m, _}:
      m
    case _:
      0n

# the header for the number at the local 0, when its cell has as many values as the local 1 says; m: how many bits
# from bit on can tell them apart. A call with another count is no call, and nothing says that it does not come
def Parts.tests(m: Nat, +bit: U32, ps: List<&2, Part>) -> Nt.Ins:
  match m ps:
    case _ Nil{}:
      Rt.Ret(Part.none())
    case _ Con{Part{n, +w}, Nil{}}:
      Rt.If.rel(Nt.Rel.eq{}, Rt.L(0n), Cd.Exp.u32(n), Rt.Eq(Rt.L(1n), Rt.N(Part.args(w)), Rt.Ret(w), Rt.Ret(Part.none())), Rt.Ret(Part.none()))
    case 0n _:
      Rt.Ret(Part.none())
    case 1n+(+p) +more:
      Rt.If.rel(Nt.Rel.eq{}, Cd.Exp.and(Rt.L(0n), Cd.Exp.u32(bit)), Cd.Exp.u32(0),
        Parts.tests(p, U32.shl(bit), Parts.with(more, bit, False{})), Parts.tests(p, U32.shl(bit), Parts.with(more, bit, True{})))

# Numbers
# -------

def Code.part(b: Nat) -> Nat:
  b

def Code.next(b: Nat) -> Nat:
  Nat.add(1n, b)

def Code.finish(b: Nat) -> Nat:
  Nat.add(2n, b)

def Code.commands(b: Nat) -> Nat:
  Nat.add(3n, b)

def Code.submit(b: Nat) -> Nat:
  Nat.add(4n, b)

def Code.cancel(b: Nat) -> Nat:
  Nat.add(5n, b)

def Code.pack(b: Nat) -> Nat:
  Nat.add(6n, b)

# go on with a call of n words that a step ended at
def Code.resume(b: Nat, n: Nat) -> Nat:
  Nat.add(n, Nat.add(7n, b))

# as many as there are collections (Runtime/impl.bend)
def Words.most() -> Nat:
  41n

# those of the parts that both roles have
def Code.codec(b: Nat) -> Nat:
  Nat.add(Words.most(), Nat.add(7n, b))

def Code.values(b: Nat) -> Nat:
  Nat.add(Cd.Code.count(), Code.codec(b))

def Code.slots(b: Nat) -> Nat:
  Nat.add(Cm.Code.count(), Code.values(b))

def Code.tell(b: Nat) -> Nat:
  Nat.add(Ss.Code.count(), Code.slots(b))

def Code.alloc(b: Nat) -> Nat:
  Nat.add(Ms.Code.count(), Code.tell(b))

def Code.block(b: Nat) -> Nat:
  Nat.add(Co.Code.count(), Code.alloc(b))

# b again, from the number Code.alloc(b)
def Code.base(a: Nat) -> Nat:
  Nat.sub(a, Code.alloc(0n))

# Code
# ----

# the pointer to the cell of the kind t at the address a
def Exp.cell(t: Nt.Cell, a: Nt.Exp) -> Nt.Exp:
  Nt.Exp.op{Nt.Op.move{}, Rt.W(Nt.Wd.ptr{t, False{}, Rt.Bottom.frame(), False{}}), a}

def Exp.inc(e: Nt.Exp) -> Nt.Exp:
  Nt.Exp.op{Nt.Op.add{}, e, Rt.N(1n)}

# the code of the reader (block.bend) for the last word of a call: its name is at the local 4 and
# the number of its values at 6. They are the words below the local 3, with nothing of use before
# them, and become the cell of a function
def Read.call(+b: Nat) -> Nt.Ins:
  +n = Rt.Op1(Nt.Op.num{}, Rt.L(6n))
  +a = {Nt.Exp.op{Nt.Op.minus{}, Rt.L(3n), Exp.inc(n)} : Nt.Exp}
  Nt.Ins.call{Code.part(b), [Rt.L(4n), n], Rt.If1(Nt.Test.ptr{}, Rt.L(7n), Bl.No(), Rt.Eq(n, Rt.N(0n), Nt.Ins.ret{Rt.L(7n)},
    Nt.Ins.let{a, Nt.Ins.store{Rt.L(8n), 0n, Rt.L(7n), Nt.Ins.set{Nt.Reg.hp(), Rt.L(3n), Nt.Ins.ret{Exp.cell(Nt.Cell.fun{}, Rt.L(8n))}}}}))}

# a word that the writer of a block refuses
def Exp.refused() -> Nt.Exp:
  Rt.W(Nt.Wd.fun{Nt.Fn.rt{Sl.Rt.done()}})

# what the call that runs made, up to Reg.hp
def Exp.made() -> Nt.Exp:
  Nt.Exp.op{Nt.Op.add{}, Ma.Low.get(Made.at()), Rt.Span(Ma.Low.get(Base.at()), Rt.Reg(Nt.Reg.hp()))}

# before a collection, which can also come when no call runs. From 2^30 words on the count stays, so it
# has 32 bits; a value of Value.words() needs far less
def Collect.first(c: Nt.Ins) -> Nt.Ins:
  Ma.Low.put(Made.at(), Nt.Exp.if{Nt.Test.eq{}, Ma.Low.get(Busy.at()), Rt.N(1n), Ma.Exp.least(Exp.made(), 1073741824n), Rt.N(0n)}, c)

# the next words start at Reg.hp
def Base.set(c: Nt.Ins) -> Nt.Ins:
  Ma.Low.put(Base.at(), Rt.Reg(Nt.Reg.hp()), c)

# start the call w, a function of Read.call; or say that a call which can not be read has no value.
# The argument is the value that is not there, and the hook waits for the value of the call. l: the
# next local
def Ins.start(+w: Nt.Exp, l: Nat) -> Nt.Ins:
  Ma.Low.put(Busy.at(), Rt.N(1n), Ma.Low.put(Made.at(), Rt.N(0n), Base.set(Rt.If1(Nt.Test.fun{}, w,
    Nt.Ins.cell{Nt.Cell.frame{}, [Rt.W(Nt.Wd.hdr{2n, Cu.Hook.fn()}), Rt.W(Nt.Wd.ptr{Nt.Cell.frame{}, False{}, Rt.Bottom.frame(), False{}})],
      Nt.Ins.goto{Sl.Exp.code(w), [w, Rt.W(Nt.Wd.ctor{Pg.Program.name.nil()}), Rt.L(l)]}},
    Nt.Ins.jump{Cu.Hook.fn(), [Exp.refused(), Rt.W(Nt.Wd.nil{})]}))))

# the hook v, k: the call that runs is done, with the value v, which may have so many words: at most
# Value.words(). Each word of the frame is a value, as a collection can come before the step ends
def Fun.reply(+b: Nat, pays: Py.Pays) -> Nt.Fun:
  Sl.Fun.of(5n, Cu.Hook.fn(), 2n, Nt.Ins.cell{Nt.Cell.frame{}, [Rt.W(Nt.Wd.hdr{5n, Cu.Hook.fn()}), Rt.Reg(Nt.Reg.next()), Ma.Low.get(Ticket.at()), Rt.L(0n), Rt.Op1(Nt.Op.u32_of_num{}, Ma.Exp.least(Ma.Exp.halves(Py.Pays.gain(pays), Exp.made()), Value.words()))],
    Nt.Ins.set{Nt.Reg.next(), Rt.L(2n), Ma.Low.put(Busy.at(), Rt.N(0n), Ma.Low.put(Done.at(), Exp.inc(Ma.Low.get(Done.at())),
      Rt.Eq(Ma.Low.get(Done.at()), Rt.N(Done.most()), Rt.Go(Code.finish(b), [Rt.W(Nt.Wd.nil{})]), Rt.Go(Code.next(b), []))))}})

# Stops
# -----

# store the words from the word i of the address a on in the cell at c, n of them
def Words.keep(n: Nat, +c: Nt.Exp, +a: Nt.Exp, +i: Nat, d: Nt.Ins) -> Nt.Ins:
  match n:
    case 0n:
      d
    case 1n+m:
      Nt.Ins.store{c, 2n+i, Nt.Exp.load{a, i}, Words.keep(m, c, a, 1n+i, d)}

# how many words the cell of a stop takes
def Collect.room(n: Nat) -> Nat:
  2n+n

# after a collection for a function of n words, which are at the address a: the function f goes
# on, or the step ends here, with these words in a cell
def Collect.then(alloc: Nat, +n: Nat, +a: Nt.Exp) -> Nt.Ins:
  +b = Code.base(alloc)
  +f = Rt.L(1n+n)
  +c = Rt.L(6n+n)
  +stop = {Nt.Ins.let{Rt.Reg(Nt.Reg.hp()), Nt.Ins.store{c, 0n, Rt.W(Nt.Wd.hdr{2n+n, Nt.Fn.rt{Code.resume(b, n)}}), Nt.Ins.store{c, 1n, f,
    Words.keep(n, c, a, 0n, Nt.Ins.set{Nt.Reg.hp(), Rt.Plus(c, Rt.N(2n+n)), Rt.Go(Code.finish(b), [Exp.cell(Nt.Cell.frame{}, c)])})}}} : Nt.Ins}
  Base.set(Ma.Low.put(Turns.at(), Exp.inc(Ma.Low.get(Turns.at())),
    Rt.Lt(Nt.Exp.if{Nt.Test.nil{}, Rt.Reg(Nt.Reg.next()), Sl.Exp.any(), Ma.Low.get(Turns.at()), Rt.N(Turns.most())}, Rt.N(Turns.most()),
      Nt.Ins.goto{f, Rt.Exp.loads(n, a, 0n)}, stop)))

# w: go on with the call w
def Fun.resume(b: Nat, +n: Nat) -> Nt.Fun:
  Rt.Def(Code.resume(b, n), 1n, Nt.Ins.goto{Nt.Exp.load{Rt.L(0n), 1n}, Rt.Exp.loads(n, Rt.L(0n), 2n)})

def Funs.resume(n: Nat, +b: Nat, +i: Nat) -> List<&2, Nt.Fun>:
  match n:
    case 0n:
      Nil{}
    case 1n+m:
      Con{Fun.resume(b, i), Funs.resume(m, b, 1n+i)}

# the start of the calls of a step, after its commands: the one that did not come to its end first
def Ins.go(+b: Nat, l: Nat) -> Nt.Ins:
  +w = Rt.L(l)
  Nt.Ins.let{Rt.Reg(Nt.Reg.next()), Nt.Ins.set{Nt.Reg.next(), Rt.W(Nt.Wd.nil{}), Ma.Low.put(Done.at(), Rt.N(0n), Ma.Low.put(Turns.at(), Rt.N(0n),
    Rt.If1(Nt.Test.nil{}, w, Rt.Go(Code.next(b), []), Base.set(Nt.Ins.goto{Nt.Exp.load{w, 0n}, [w]}))))}}

# The calls that wait
# -------------------
#
# They are a queue. The state of the slot of a ticket is 0 when the ticket is not in it, 1 when it is
# the last one, and else 2 more than the ticket after it. A call that was cancelled leaves nil in its
# place, and a new call with this ticket goes there.

# t: the slot of the ticket t, a U32, to the state and the value
def Queue.put(+b: Nat, i: Nt.Exp, state: Nt.Exp, v: Nt.Exp, c: Nt.Ins) -> Nt.Ins:
  Nt.Ins.call{Ss.Code.put(Code.slots(b)), [i, state, v], c}

# t, w: the call w with the ticket t waits; none when there is no such slot
def Fun.submit(+b: Nat, +s: Ss.Slots) -> Nt.Fun:
  +t = Rt.L(0n)
  +w = Rt.L(1n)
  +i = Rt.L(2n)
  +n = Exp.inc(Rt.Op1(Nt.Op.num{}, t))
  +last = Rt.L(5n)
  +ok = Rt.Ret(Nt.Wd.num{0n})
  Rt.Def(Code.submit(b), 2n, Nt.Ins.let{Ss.Slot.ticket(t), Nt.Ins.let{Ss.Slot.state(s, i),
    Rt.Eq(Rt.L(3n), Rt.N(0n), Queue.put(b, i, Rt.N(1n), w, Rt.If1(Nt.Test.none{}, Rt.L(4n), Bl.No(), Nt.Ins.let{Ma.Low.get(Last.at()), Ma.Low.put(Last.at(), n,
      Rt.Eq(Ma.Low.get(First.at()), Rt.N(0n), Ma.Low.put(First.at(), n, ok),
        Nt.Ins.store{Rt.Plus(Rt.A(Ss.Slots.states(s)), Nt.Exp.op{Nt.Op.mul{}, Rt.Sub(last, Rt.N(1n)), Rt.N(2n)}), 0n, Exp.inc(n), ok}))})),
      Queue.put(b, i, Rt.L(3n), w, ok))}})

# t: nobody needs the call t any more
def Fun.cancel(+b: Nat, +s: Ss.Slots) -> Nt.Fun:
  +t = Rt.L(0n)
  +i = Rt.L(1n)
  +ok = Rt.Ret(Nt.Wd.num{0n})
  +wait = {Nt.Ins.let{Ss.Slot.ticket(t), Nt.Ins.let{Ss.Slot.state(s, i), Rt.Eq(Rt.L(2n), Rt.N(0n), ok, Queue.put(b, i, Rt.L(2n), Rt.W(Nt.Wd.nil{}), ok))}} : Nt.Ins}
  Rt.Def(Code.cancel(b), 1n, Rt.Eq(Ma.Low.get(Busy.at()), Rt.N(1n), Rt.If.rel(Nt.Rel.eq{}, t, Ma.Low.get(Ticket.at()),
    Ma.Low.put(Busy.at(), Rt.N(0n), Nt.Ins.set{Nt.Reg.next(), Rt.W(Nt.Wd.nil{}), ok}), wait), wait))

# start the next call that waits
def Fun.next(+b: Nat, +s: Ss.Slots) -> Nt.Fun:
  +i = Rt.L(1n)
  +w = Rt.L(3n)
  +after = {Nt.Exp.if{Nt.Test.eq{}, Rt.L(2n), Rt.N(1n), Rt.N(0n), Rt.Sub(Rt.L(2n), Rt.N(1n))} : Nt.Exp}
  Sl.Fun.of(2n, Nt.Fn.rt{Code.next(b)}, 0n, Rt.Eq(Ma.Low.get(First.at()), Rt.N(0n), Rt.Go(Code.finish(b), [Rt.W(Nt.Wd.nil{})]),
    Nt.Ins.let{Rt.Op1(Nt.Op.u32_of_num{}, Rt.Sub(Ma.Low.get(First.at()), Rt.N(1n))), Nt.Ins.let{Ss.Slot.ticket(Rt.L(0n)), Nt.Ins.let{Ss.Slot.state(s, i), Nt.Ins.let{Ss.Slot.value(s, i),
      Ma.Low.put(First.at(), after, Ss.Slot.free(Code.slots(b), i, Rt.If1(Nt.Test.nil{}, w, Rt.Go(Code.next(b), []),
        Ma.Low.put(Ticket.at(), Rt.L(0n), Ins.start(w, 5n)))))}}}}))

# The commands of a row
# ---------------------

# the code h for the command with the number t, which is at the local 2; else m
def Tag.if(t: U32, h: Nt.Ins, m: Nt.Ins) -> Nt.Ins:
  Rt.If.rel(Nt.Rel.eq{}, Rt.L(2n), Cd.Exp.u32(t), h, m)

# go on with the commands from the place x on, or give up when the local l is none
def Go.commands(b: Nat, x: Nt.Exp) -> Nt.Ins:
  Rt.Go(Code.commands(b), [Rt.L(0n), x])

def Go.sure(+l: Nat, b: Nat, x: Nt.Exp) -> Nt.Ins:
  Rt.If1(Nt.Test.none{}, Rt.L(l), Sl.Ins.stuck(), Go.commands(b, x))

# p, x: the commands from the place x on. The tag goes to the local 2, and the place after it to 3.
# A helper has no offers of its own, so nobody answers one
def Fun.commands(+b: Nat) -> Nt.Fun:
  +c = Code.codec(b)
  +v = Code.values(b)
  +p = Rt.L(0n)
  +x = Rt.L(3n)
  +next = Cm.Exp.next()
  +call = {Nt.Exp.if{Nt.Test.none{}, Rt.L(7n), Sl.Exp.any(), Rt.W(Nt.Wd.opq{}), Rt.L(7n)} : Nt.Exp}
  +submit = {Cd.Field.get(c, p, x, Cd.Field.get(c, p, next, Cd.Field.get(c, p, next, Nt.Ins.call{Cm.Code.handle(v), [p, next, Rt.L(5n), Rt.Op1(Nt.Op.num{}, Rt.L(6n))],
    Nt.Ins.call{Code.submit(b), [Rt.L(4n), call], Go.sure(8n, b, next)}}))) : Nt.Ins}
  +cancel = {Cd.Field.get(c, p, x, Nt.Ins.call{Code.cancel(b), [Rt.L(4n)], Go.commands(b, next)}) : Nt.Ins}
  +evict = {Cd.Field.get(c, p, x, Nt.Ins.call{Cm.Code.evict(v), [p, next, Rt.Op1(Nt.Op.num{}, Rt.L(4n))], Go.commands(b, Rt.L(5n))}) : Nt.Ins}
  +hint = {Go.commands(b, x) : Nt.Ins}
  Rt.Def(Code.commands(b), 2n, Cd.Field.get(c, p, Rt.L(1n), Nt.Ins.let{next,
    Tag.if(0, Ins.go(b, 4n), Tag.if(3, submit, Tag.if(4, cancel, Tag.if(9, evict, Tag.if(11, hint, Tag.if(12, hint, Sl.Ins.stuck()))))))}))

# The end of a step
# -----------------
#
# Past the cells: the fields of the message, then the blocks one after the other, then the message.
# The head grows down and the entries grow up from the same address, so they are one row of fields.

# the address of the word p, in bytes, and the number x as a U32
def Exp.address(p: Nt.Exp) -> Nt.Exp:
  Rt.Op1(Nt.Op.u32_of_num{}, Nt.Exp.op{Nt.Op.mul{}, Rt.Num(p), Rt.N(8n)})

def Exp.length(x: Nt.Exp) -> Nt.Exp:
  Rt.Op1(Nt.Op.u32_of_num{}, x)

def Exp.back(a: Nt.Exp, n: Nat) -> Nt.Exp:
  Nt.Exp.op{Nt.Op.minus{}, a, Rt.N(n)}

# store the words es from the address a on
def Words.store(es: List<&2, Nt.Exp>, +a: Nt.Exp, +i: Nat, c: Nt.Ins) -> Nt.Ins:
  match es:
    case Nil{}:
      c
    case Con{e, rest}:
      Nt.Ins.store{a, i, e, Words.store(rest, a, 1n+i, c)}

# make the memory reach n words past p, with the next local at i
def Ins.ensure(p: Nt.Exp, n: Nat, i: Nat, c: Nt.Ins) -> Nt.Ins:
  Nt.Ins.call{Rt.Rt.ensure(), [Rt.Plus(p, Rt.N(n))], Rt.If1(Nt.Test.none{}, Rt.L(i), Rt.Ret(Nt.Status.memory()), c)}

# w: end the step with all that is done, and keep the call w, or nil, for the next one
def Fun.finish(+b: Nat, +y: Rt.Layout) -> Nt.Fun:
  +count = Ma.Low.get(Done.at())
  +mid = {Nt.Exp.op{Nt.Op.add{}, Nt.Exp.op{Nt.Op.mul{}, count, Rt.N(3n)}, Rt.N(1n)} : Nt.Exp}
  Rt.Def(Code.finish(b), 1n, Nt.Ins.let{Rt.Reg(Nt.Reg.next()), Nt.Ins.let{Rt.Plus(Rt.Exp.free(y), mid), Nt.Ins.set{Nt.Reg.next(), Rt.L(0n), Ins.ensure(Rt.L(2n), Nat.mul(5n, Done.most()), 3n,
    Rt.Go(Code.pack(b), [Rt.L(1n), Rt.L(2n), Rt.L(2n), Rt.Plus(Rt.L(2n), Nt.Exp.op{Nt.Op.mul{}, count, Rt.N(5n)}), Rt.L(2n), Rt.N(0n)]))}}})

# w, h, e, p, m, k: the cells w of the calls that are done to the message. h: where the head starts now, e: where the
# entries end, p: where the next block goes, m: where the entries start, k: the key of the next block
def Fun.pack(+b: Nat) -> Nt.Fun:
  +w = Rt.L(0n)
  +h = Rt.L(1n)
  +e = Rt.L(2n)
  +p = Rt.L(3n)
  +m = Rt.L(4n)
  +k = Rt.L(5n)
  +x = Rt.L(7n)
  +key = Rt.Op1(Nt.Op.u32_of_num{}, k)
  +end = {Nt.Ins.store{Exp.back(h, 1n), 0n, Cd.Exp.u32(7), Ins.ensure(p, Nat.mul(8n, Done.most()), 6n,
    Nt.Ins.call{Ms.Code.tell(Code.tell(b)), [p, Exp.back(h, 1n), Rt.Span(Exp.back(h, 1n), m), Rt.Span(m, e)], Nt.Ins.store{Rt.A(0n), 0n, Nt.Exp.op{Nt.Op.slot{}, p, Rt.L(7n)}, Rt.Ret(Nt.Status.more())}})} : Nt.Ins}
  +ticket = {Nt.Exp.load{w, 2n} : Nt.Exp}
  +none = {Words.store([Cd.Exp.u32(5), ticket], Exp.back(h, 2n), 0n, Rt.Go(Code.pack(b), [Nt.Exp.load{w, 1n}, Exp.back(h, 2n), e, p, m, k])) : Nt.Ins}
  +ready = {Words.store([Cd.Exp.u32(4), ticket, key], Exp.back(h, 3n), 0n, Words.store([Exp.address(p), Exp.length(x), Cd.Exp.u32(2), key, Cd.Exp.u32(0)], e, 0n,
    Rt.Go(Code.pack(b), [Nt.Exp.load{w, 1n}, Exp.back(h, 3n), Rt.Plus(e, Rt.N(5n)), Rt.Plus(p, Rt.Op1(Nt.Op.words{}, x)), m, Exp.inc(k)]))) : Nt.Ins}
  Rt.Def(Code.pack(b), 6n, Rt.If1(Nt.Test.nil{}, w, end, Ins.ensure(p, Nat.add(4n, Nat.mul(3n, Value.words())), 6n,
    Bl.Block.write.most(Code.block(b), p, Nt.Exp.load{w, 3n}, Value.words(), Rt.Op1(Nt.Op.num{}, Nt.Exp.load{w, 4n}), Rt.If1(Nt.Test.none{}, x, none, ready)))))

# p, n: a step with the row in the n bytes at p
def Fun.run(b: Nat) -> Nt.Fun:
  +k = Rt.A(Rt.Bottom.frame())
  Rt.Def(Rt.Rt.run(), 2n, Nt.Ins.store{k, 0n, Rt.W(Nt.Wd.hdr{2n, Nt.Fn.rt{Sl.Rt.done()}}), Nt.Ins.store{k, 1n, Rt.W(Nt.Wd.none{}), Go.commands(b, Rt.N(0n))}})

# Cuts
# ----

# the word for the function g of the cut of a frame with n values, one of which is not there
def Part.word(n: Nat, g: Nt.Fn) -> Nt.Wd:
  match n:
    case 2n+m:
      Nt.Wd.hdr{2n+m, g}
    case _:
      Nt.Wd.fun{g}

def Cuts.parts(cs: List<&2, Cu.Cut>, +ns: Nm.Names) -> List<&2, Part>:
  match cs:
    case Nil{}:
      Nil{}
    case Con{Cu.Cut{f, n, _, Fl.Block{g, _, _, _}}, rest}:
      Con{Part{Nm.Names.frame(ns, f), Part.word(n, g)}, Cuts.parts(rest, ns)}

# The program
# -----------

# the first row comes when Reg.hp is before the nursery of the role: then no call is there
def Alloc.first(+c: Nt.Ins, y: Rt.Layout) -> Nt.Ins:
  Rt.Lt(Rt.Reg(Nt.Reg.hp()), Rt.A(Rt.Layout.start(y)), Ma.Low.put(First.at(), Rt.N(0n), Ma.Low.put(Busy.at(), Rt.N(0n), c)), c)

# the runtime with the first and the last function of a step of a helper
def Fun.role(f: Nt.Fun, +b: Nat, y: Rt.Layout) -> Nt.Fun:
  match f:
    case Nt.Fun{+g, n, +c}:
      Bool.pick(Nt.Fun, Nt.Fn.is_eq(g, Nt.Fn.rt{Rt.Rt.run()}), Fun.run(b), Nt.Fun{g, n, Bool.pick(Nt.Ins, Nt.Fn.is_eq(g, Nt.Fn.rt{Rt.Rt.alloc()}), Alloc.first(c, y), c)})

def Runtime.role(fs: List<&2, Nt.Fun>, +b: Nat, +y: Rt.Layout) -> List<&2, Nt.Fun>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{f, rest}:
      Con{Fun.role(f, b, y), Runtime.role(rest, b, y)}

# y: the layout of the target; ps: the frames that a call can start from
def Role.funs(+b: Nat, +y: Rt.Layout, +ns: Nm.Names, ps: List<&2, Part>) -> List<&2, Nt.Fun>:
  +s = Ss.Slots.of(y)
  List.append(&2, Nt.Fun, [Rt.Def(Code.part(b), 2n, Parts.tests(24n, 1, ps)), Fun.next(b, s), Fun.finish(b, Ss.Layout.role(y)), Fun.commands(b), Fun.submit(b, s), Fun.cancel(b, s), Fun.pack(b)],
    List.append(&2, Nt.Fun, Funs.resume(Words.most(), b, 0n), List.append(&2, Nt.Fun, Cd.Codec.funs(Code.codec(b)),
      List.append(&2, Nt.Fun, Cm.Commands.funs(Cm.Ways{Code.values(b), Code.codec(b), Code.block(b), Code.slots(b), s}), List.append(&2, Nt.Fun, Ss.Slots.funs(Code.slots(b), s),
        List.append(&2, Nt.Fun, Ms.Message.funs(Code.tell(b), Code.codec(b)), List.append(&2, Nt.Fun, Co.Collect.funs(Code.alloc(b), y), Bl.Block.funs(Code.block(b), ns, Read.call(b)))))))))

# hs: the homes of the role, which has the cuts cs
def Worker.of(~memory: Rt.Layout, st: List<&2, Nt.Fun>, hs: List<&2, Nt.Part>, cs: List<&2, Cu.Cut>, +b: Nat, +ns: Nm.Names) -> Rup.Source:
  Rup.Source{Runtime.role(Co.Runtime.funs(~Collect.room, ~(c => Collect.first(c)), ~(a => n => x => Collect.then(a, n, x)), Code.alloc(b), memory), b, Ss.Layout.role(memory)), List.append(&2, Nt.Fun, st, Role.funs(b, memory, ns, Cuts.parts(cs, ns))), hs}

def Worker.with(~memory: Rt.Layout, ~limits: Cfg.Limits, ~pays: Py.Pays, st: List<&2, Nt.Fun>, +ps: List<&2, Fs.Part>, +b: Nat, ns: Nm.Names, few: Bool) -> Maybe<&2, Rup.Source>:
  match few:
    case True{}:
      +cs = Cu.Parts.cuts(ps, 0n, Cu.End.call{})
      Some{Worker.of(~memory, st, Cu.Homes.role(Cu.Parts.funs(~limits, ps), Cu.Cuts.blocks(cs), Fun.reply(b, pays)), cs, b, ns)}
    case False{}:
      None{}

# the helper of the program p; none when p has too many names, or one that a role needs
def Prog.worker(~memory: Rt.Layout, ~limits: Cfg.Limits, ~pays: Py.Pays, +p: Fs.Prog) -> Maybe<&2, Rup.Source>:
  match p:
    case Fs.Prog{+st, +ps}:
      +ss = Sl.Home.funs(~limits, st)
      +ns = Nm.Prog.names(Fs.Prog{st, ps})
      Worker.with(~memory, ~limits, ~pays, ss, ps, Nat.add(Rt.Rt.start(), List.length(&2, Nt.Fun, ss)), ns, Cu.Parts.are_apart(ps) && Nm.Names.are_few(ns))
