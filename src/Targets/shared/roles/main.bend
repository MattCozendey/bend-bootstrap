import Base
import ../../../Program/impl.bend as Pg
import ../../../Compiler/shared.bend as Cfg
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Flow/impl.bend as Fl
import ../../../Compiler/Flow/spec.bend as Fs
import ../../../Compiler/Select/impl.bend as Sl
import ../../../Compiler/Runtime/impl.bend as Rt
import ../../../Compiler/Runtime/program.bend as Rup
import ./names.bend as Nm
import ./codec.bend as Cd
import ./block.bend as Bl
import ./cut.bend as Cu
import ./slots.bend as Ss
import ./collect.bend as Co
import ./message.bend as Me
import ./commands.bend as Cm
import ./pays.bend as Py
import ../../Pair/tuning.bend as Pt

# The main that offers calls
# ==========================
#
# A program that runs as always, but for three things. It gets rows of commands and gives messages
# (Pair/role.bend). Where it pushes a frame F and calls A, it may offer the call B that F makes
# after A: then it goes on with A under the frame of a join in place of F. And when A gives its
# value there, it needs the answer to the offer. With a value of B, F goes on in its cut (cut.bend);
# without one, F goes on as always. The call A can make offers of its own
# before that, and the last one is the first that is needed: so the ticket of an offer is one more
# than how many others wait for their frame.

# Places
# ------
#
# Words of the memory that no function of the runtime uses, but Word.at only within a row of
# commands: none of them is a pointer when a collection can start.

# how many words the program makes between two offers now, and how many of them come after the next
# collection
def Dist.at() -> Nat:
  25n

def Carry.at() -> Nat:
  28n

# the most words of an offer now
def Most.at() -> Nat:
  38n

# the ticket of the next offer
def Ticket.at() -> Nat:
  26n

# the list of bytes that this row brought
def Word.at() -> Nat:
  27n

# what Reg.next is at the end of a step: 0 what the input goes to, 1 the call A that goes on after
# an offer, 2 the value of A that waits for an answer
def Rest.at() -> Nat:
  30n

# the free choice
# ---------------

# the most words of an offer
def Offer.words() -> Nat:
  1024n

# how many offers can wait for their frame
def Open.most() -> Nat:
  64n

# their tickets go from 1 to Open.most, and each one has its slot
def open.fits() -> {Nat.is_lt(Open.most(), U32.to_nat(Pt.slots())) == True{} : Bool}:
  {==}

# the most words of a call that waits while its offer goes over
def Args.most() -> Nat:
  24n

# Numbers
# -------

def Code.commands(b: Nat) -> Nat:
  b

def Code.act(b: Nat) -> Nat:
  Nat.add(1n, b)

def Code.input(b: Nat) -> Nat:
  Nat.add(2n, b)

def Code.levels(b: Nat) -> Nat:
  Nat.add(3n, b)

def Code.join(b: Nat) -> Nat:
  Nat.add(4n, b)

def Code.resume(b: Nat) -> Nat:
  Nat.add(5n, b)

def Code.settle(b: Nat) -> Nat:
  Nat.add(6n, b)

def Code.slots(b: Nat) -> Nat:
  Nat.add(7n, b)

def Code.collect(b: Nat) -> Nat:
  Nat.add(Ss.Code.count(), Code.slots(b))

def Code.reads(b: Nat) -> Nat:
  Nat.add(Co.Code.count(), Code.collect(b))

def Code.codec(b: Nat) -> Nat:
  Nat.add(Cm.Code.count(), Code.reads(b))

def Code.block(b: Nat) -> Nat:
  Nat.add(Cd.Code.count(), Code.codec(b))

# the offer with n words of the call A
def Code.offer(b: Nat, n: Nat, blocks: Nat) -> Nat:
  Nat.add(n, Nat.add(blocks, Code.block(b)))

# Code
# ----

def Low.get(a: Nat) -> Nt.Exp:
  Nt.Exp.load{Rt.A(a), 0n}

def Low.put(a: Nat, e: Nt.Exp, c: Nt.Ins) -> Nt.Ins:
  Nt.Ins.store{Rt.A(a), 0n, e, c}

# the slot of the ticket of the next offer, and that of the last one that waits
def Exp.next_slot() -> Nt.Exp:
  Nt.Exp.op{Nt.Op.mul{}, Low.get(Ticket.at()), Rt.N(2n)}

def Exp.last() -> Nt.Exp:
  Nt.Exp.op{Nt.Op.mul{}, Rt.Sub(Low.get(Ticket.at()), Rt.N(1n)), Rt.N(2n)}

# x halved n times
def Exp.halves(n: Nat, x: Nt.Exp) -> Nt.Exp:
  match n:
    case 0n:
      x
    case 1n+p:
      Rt.Op1(Nt.Op.half{}, Exp.halves(p, x))

# the least of x and the number n
def Exp.least(+x: Nt.Exp, +n: Nat) -> Nt.Exp:
  Nt.Exp.if{Nt.Test.lt{}, x, Rt.N(n), x, Rt.N(n)}

# The mark
# --------
#
# While the program runs, Reg.next is the address after which a call is offered, or Reg.lim when that
# comes first. A function that pushes a frame tests it in place of Reg.lim (Fun.site), so a program
# without offers takes no more steps than always. Nothing else reads this register then.

# offer the next call after d more words
def Mark.set(+d: Nt.Exp, c: Nt.Ins) -> Nt.Ins:
  +far = Rt.Plus(Rt.Reg(Nt.Reg.hp()), d)
  +lim = Rt.Reg(Nt.Reg.lim())
  Nt.Ins.set{Nt.Reg.next(), Nt.Exp.if{Nt.Test.lt{}, far, lim, far, lim}, Low.put(Carry.at(), Nt.Exp.if{Nt.Test.lt{}, far, lim, Rt.N(0n), Rt.Span(lim, far)}, c)}

def Mark.off(c: Nt.Ins) -> Nt.Ins:
  Nt.Ins.set{Nt.Reg.next(), Rt.W(Nt.Wd.nil{}), c}

# go on after a collection
def Collect.on(b: Nat, +n: Nat, +a: Nt.Exp) -> Nt.Ins:
  Mark.set(Low.get(Carry.at()), Co.Go.on(b, n, a))

# the distance d, and offers of at most m words
def Dist.set(d: Nt.Exp, m: Nt.Exp, c: Nt.Ins) -> Nt.Ins:
  Low.put(Dist.at(), d, Low.put(Most.at(), m, Mark.set(Low.get(Dist.at()), c)))

# an offer helped
def Dist.good(p: Py.Pays, c: Nt.Ins) -> Nt.Ins:
  Dist.set(Rt.N(Py.Pays.work(p)), Rt.N(Offer.words()), c)

# an offer did not help. The distance is less than twice Pays.most, so the sum in Mark.set has 32 bits
def Dist.bad(+p: Py.Pays, c: Nt.Ins) -> Nt.Ins:
  +d = Low.get(Dist.at())
  +h = Exp.halves(Py.Pays.small(p), d)
  +least = Rt.N(Py.Pays.least(p))
  Dist.set(Nt.Exp.if{Nt.Test.lt{}, d, Rt.N(Py.Pays.most(p)), Nt.Exp.op{Nt.Op.add{}, d, d}, d}, Nt.Exp.if{Nt.Test.lt{}, h, least, least, Exp.least(h, Offer.words())}, c)

# the address of the word p, in bytes
def Exp.address(p: Nt.Exp) -> Nt.Exp:
  Rt.Op1(Nt.Op.u32_of_num{}, Nt.Exp.op{Nt.Op.mul{}, Rt.Num(p), Rt.N(8n)})

def Exp.length(x: Nt.Exp) -> Nt.Exp:
  Rt.Op1(Nt.Op.u32_of_num{}, x)

def Ret.memory() -> Nt.Ins:
  Rt.Ret(Nt.Status.memory())

def Ret.none() -> Nt.Ins:
  Sl.Ins.stuck()

# end the step with the message from the address p on, of x bytes
def Ret.message(p: Nt.Exp, x: Nt.Exp) -> Nt.Ins:
  Nt.Ins.store{Rt.A(0n), 0n, Nt.Exp.op{Nt.Op.slot{}, p, x}, Rt.Ret(Nt.Status.more())}

# make the memory reach n words past p, with the next local at i
def Ins.ensure(p: Nt.Exp, n: Nat, i: Nat, c: Nt.Ins) -> Nt.Ins:
  Nt.Ins.call{Rt.Rt.ensure(), [Rt.Plus(p, Rt.N(n))], Rt.If1(Nt.Test.none{}, Rt.L(i), Ret.memory(), c)}

# Commands
# --------

def Tag.if(t: U32, h: Nt.Ins, m: Nt.Ins) -> Nt.Ins:
  Rt.If.rel(Nt.Rel.eq{}, Rt.L(2n), Cd.Exp.u32(t), h, m)

# the place after what was read
def Exp.next() -> Nt.Exp:
  Low.get(Cd.Place.at())

# go on with the commands from the place x on
def Go.commands(b: Nat, x: Nt.Exp) -> Nt.Ins:
  Rt.Go(Code.commands(b), [Rt.L(0n), x])

# p, x: the commands from the place x on. The tag goes to the local 2, and the place after it to 3
def Fun.commands(+b: Nat, +pays: Py.Pays) -> Nt.Fun:
  +c = Code.codec(b)
  +p = Rt.L(0n)
  +bytes = {Cd.Field.get(c, p, Rt.L(3n), Nt.Ins.let{Exp.next(), Nt.Ins.let{Nt.Exp.op{Nt.Op.add{}, Rt.L(5n), Rt.Op1(Nt.Op.num{}, Rt.L(4n))},
    Nt.Ins.call{Code.input(b), [p, Rt.L(5n), Rt.L(6n), Rt.W(Nt.Wd.ctor{Pg.Program.name.nil()})], Low.put(Word.at(), Rt.L(7n), Go.commands(b, Rt.L(6n)))}}}) : Nt.Ins}
  +begin = {Low.put(Dist.at(), Rt.N(Py.Pays.work(pays)), Low.put(Most.at(), Rt.N(Py.Pays.least(pays)), Low.put(Ticket.at(), Rt.N(1n), Low.put(Rest.at(), Rt.N(0n), Nt.Ins.store{Rt.A(Rt.Bottom.frame()), 0n, Rt.W(Nt.Wd.hdr{2n, Nt.Fn.rt{Sl.Rt.done()}}),
    Nt.Ins.store{Rt.A(Rt.Bottom.frame()), 1n, Rt.W(Nt.Wd.none{}), bytes}})))) : Nt.Ins}
  +local = {Cd.Field.get(c, p, Rt.L(3n), Ss.Slot.put(Code.slots(b), Ss.Slot.ticket(Rt.L(4n)), Ss.State.local{}, Rt.W(Nt.Wd.nil{}), Go.commands(b, Exp.next()))) : Nt.Ins}
  +value = {Cd.Field.get(c, p, Rt.L(3n), Cd.Field.get(c, p, Exp.next(), Cd.Field.get(c, p, Exp.next(), Nt.Ins.call{Cm.Code.handle(Code.reads(b)), [p, Exp.next(), Rt.L(5n), Rt.Op1(Nt.Op.num{}, Rt.L(6n))],
    Rt.If1(Nt.Test.none{}, Rt.L(7n), Ret.none(), Ss.Slot.put(Code.slots(b), Ss.Slot.ticket(Rt.L(4n)), Ss.State.value{}, Rt.L(7n), Go.commands(b, Exp.next())))}))) : Nt.Ins}
  +evict = {Cd.Field.get(c, p, Rt.L(3n), Nt.Ins.call{Cm.Code.evict(Code.reads(b)), [p, Exp.next(), Rt.Op1(Nt.Op.num{}, Rt.L(4n))], Go.commands(b, Rt.L(5n))}) : Nt.Ins}
  +hint = {Go.commands(b, Rt.L(3n)) : Nt.Ins}
  Rt.Def(Code.commands(b), 2n, Cd.Field.get(c, p, Rt.L(1n), Nt.Ins.let{Exp.next(),
    Tag.if(0, Rt.Go(Code.act(b), []), Tag.if(6, local, Tag.if(7, value, Tag.if(9, evict, Tag.if(11, hint, Tag.if(12, hint, Tag.if(2, bytes, Tag.if(1, begin, Ret.none()))))))))}))

# p, x, e, r: the list of the bytes from the place x to e, before r
def Fun.input(+b: Nat) -> Nt.Fun:
  Rt.Def(Code.input(b), 4n, Rt.Eq(Rt.L(1n), Rt.L(2n), Nt.Ins.ret{Rt.L(3n)}, Nt.Ins.let{Rt.Sub(Rt.L(2n), Rt.N(1n)),
    Nt.Ins.cell{Nt.Cell.ctor{Pg.Program.name.con(), 2n}, [Nt.Exp.byte{Rt.L(0n), Rt.L(4n)}, Rt.L(3n)], Rt.Go(Code.input(b), [Rt.L(0n), Rt.L(1n), Rt.L(4n), Rt.L(5n)])}}))

# What goes on
# ------------
#
# After an offer Reg.next is a cell with the function of A, the cut of F, and the words of the
# call A, the frame F last. While the value of A waits, it is a cell of the frame of the join and this
# value. The frame of a join has the frame F and its cut.

# the end of a row
def Fun.act(+b: Nat) -> Nt.Fun:
  +w = Rt.L(0n)
  +size = {Nt.Exp.op{Nt.Op.size{}, Nt.Exp.load{w, 0n}, w} : Nt.Exp}
  +frame = {Nt.Exp.load{Rt.Plus(Rt.Op1(Nt.Op.adr{}, w), Rt.Sub(size, Rt.N(1n))), 0n} : Nt.Exp}
  +call = {Nt.Ins.cell{Nt.Cell.frame{}, [Rt.W(Nt.Wd.hdr{3n, Nt.Fn.rt{Code.join(b)}}), frame, Nt.Exp.load{w, 1n}],
    Nt.Ins.set{Nt.Reg.next(), Rt.W(Nt.Wd.nil{}), Rt.Go(Code.resume(b), [w, Rt.Sub(size, Rt.N(3n)), Rt.L(1n)])}} : Nt.Ins}
  +wait = {Nt.Ins.set{Nt.Reg.next(), Rt.W(Nt.Wd.nil{}), Rt.Go(Code.settle(b), [Nt.Exp.load{w, 2n}, Nt.Exp.load{w, 1n}])} : Nt.Ins}
  Rt.Def(Code.act(b), 0n, Nt.Ins.let{Rt.Reg(Nt.Reg.next()), Rt.Eq(Low.get(Rest.at()), Rt.N(1n), Low.put(Rest.at(), Rt.N(0n), call),
    Rt.Eq(Low.get(Rest.at()), Rt.N(2n), Low.put(Rest.at(), Rt.N(0n), wait), Rt.Go(Rt.Rt.turn(), [Low.get(Word.at())])))})

def Exps.args(n: Nat, +w: Nt.Exp, +i: Nat, k: Nt.Exp) -> List<&2, Nt.Exp>:
  match n:
    case 0n:
      [k]
    case 1n+m:
      Con{Nt.Exp.load{w, i}, Exps.args(m, w, 1n+i, k)}

def Resume.tests(n: Nat) -> Nt.Ins:
  match n:
    case 0n:
      Ret.none()
    case 1n+(+m):
      Rt.Eq(Rt.L(1n), Rt.N(m), Nt.Ins.goto{Nt.Exp.load{Rt.L(0n), 0n}, Exps.args(m, Rt.L(0n), 2n, Rt.L(2n))}, Resume.tests(m))

# w, n, k: go on with the call A in w, of n words and the frame k
def Fun.resume(b: Nat) -> Nt.Fun:
  Rt.Def(Code.resume(b), 3n, Mark.set(Low.get(Dist.at()), Resume.tests(Args.most())))

# v, j: the last offer has its answer, and F goes on with the value v of A: with its own code, or with
# the one that asks the hook for the value of B. No offer comes before that
def Fun.settle(+b: Nat, +pays: Py.Pays, +s: Ss.Slots) -> Nt.Fun:
  +f = {Nt.Exp.load{Rt.L(1n), 1n} : Nt.Exp}
  Rt.Def(Code.settle(b), 2n, Nt.Ins.let{Exp.last(), Nt.Ins.let{Ss.Slot.state(s, Rt.L(2n)),
    Low.put(Ticket.at(), Rt.Sub(Low.get(Ticket.at()), Rt.N(1n)),
      Rt.Eq(Rt.L(3n), Rt.N(Ss.State.number(Ss.State.value{})), Dist.good(pays, Nt.Ins.goto{Nt.Exp.load{Rt.L(1n), 2n}, [Rt.L(0n), f]}),
        Rt.Eq(Rt.L(3n), Rt.N(Ss.State.number(Ss.State.local{})), Ss.Slot.free(Code.slots(b), Rt.L(2n), Dist.bad(pays, Nt.Ins.goto{Nt.Exp.load{f, 0n}, [Rt.L(0n), f]})), Ret.none())))}})

# the hook f, x, k: give the value that came for the offer that Fun.settle ended
def Fun.answer(b: Nat, +s: Ss.Slots) -> Nt.Fun:
  Nt.Fun{Cu.Hook.fn(), 3n, Nt.Ins.let{Exp.next_slot(), Nt.Ins.let{Ss.Slot.value(s, Rt.L(3n)), Ss.Slot.free(Code.slots(b), Rt.L(3n), Sl.Ins.give(Rt.L(4n), Rt.L(2n)))}}}

# Messages
# --------

# v, j: A gave v to the frame of a join. Without an answer yet, the step ends
def Fun.join(+b: Nat, +y: Rt.Layout, s: Ss.Slots) -> Nt.Fun:
  +p = Rt.L(3n)
  +ticket = Rt.Op1(Nt.Op.u32_of_num{}, Rt.Sub(Low.get(Ticket.at()), Rt.N(1n)))
  +wait = {Nt.Ins.cell{Nt.Cell.frame{}, [Rt.W(Nt.Wd.hdr{3n, Nt.Fn.rt{Code.join(b)}}), Rt.L(1n), Rt.L(0n)],
    Nt.Ins.set{Nt.Reg.next(), Rt.L(2n), Low.put(Rest.at(), Rt.N(2n), Nt.Ins.let{Rt.Exp.free(y), Ins.ensure(p, 8n, 4n,
      Me.Tell.put(Me.Last.wait([ticket]), Nil{}, Code.codec(b), p, Rt.N(0n), 5n, x => _ => Ret.message(p, x)))})}} : Nt.Ins}
  Sl.Fun.of(3n, Nt.Fn.rt{Code.join(b)}, 2n, Ss.Slot.is(s, Exp.last(), Ss.State.open{}, wait, Rt.Go(Code.settle(b), [Rt.L(0n), Rt.L(1n)])))

# p, s, f, i, m: entries for the words of the frame f from the last value down to the first, with
# none for those that m says stay. i: how many are left. Gives the stack after them. The first
# value is the last entry, on top
def Fun.levels(+b: Nat) -> Nt.Fun:
  +i = Rt.L(3n)
  +bit = Cd.Exp.and(Rt.Op.u32(Nt.Prim.u32_shrn{}, Rt.L(4n), Rt.Op.u32(Nt.Prim.u32_to_nat{}, Rt.Op1(Nt.Op.u32_of_num{}, i), Sl.Exp.any())), Cd.Exp.u32(1))
  Rt.Def(Code.levels(b), 5n, Rt.Eq(i, Rt.N(0n), Nt.Ins.ret{Rt.L(1n)},
    Nt.Ins.store{Rt.L(1n), 0n, Nt.Exp.if{Nt.Test.rel{Nt.Rel.eq{}}, bit, Cd.Exp.u32(0), Rt.W(Nt.Wd.none{}), Nt.Exp.load{Rt.Plus(Rt.Op1(Nt.Op.adr{}, Rt.L(2n)), i), 1n}},
      Nt.Ins.store{Rt.L(1n), 1n, Rt.N(0n), Rt.Go(Code.levels(b), [Rt.L(0n), Rt.Plus(Rt.L(1n), Rt.N(2n)), Rt.L(2n), Rt.Sub(i, Rt.N(1n)), Rt.L(4n)])}}))

# n words of a call A, the frame F last; then a header with the function of A, the name of F, its
# mask, and the function of its cut: offer the call B of F, or go on with A
def Fun.offer(+b: Nat, +bs: Nat, +y: Rt.Layout, pays: Py.Pays, +n: Nat) -> Nt.Fun:
  +c = Code.codec(b)
  +args = Sl.Exp.locs(n, 0n, Nil{})
  +frame = Rt.L(Nat.sub(n, 1n))
  +g = Rt.L(n)
  +p = Rt.L(Nat.add(5n, n))
  +z = Rt.Plus(p, Rt.N(Nat.add(40n, Offer.words())))
  +levels = Rt.L(Nat.add(6n, n))
  +end = Rt.L(Nat.add(9n, n))
  +t = Rt.Op1(Nt.Op.u32_of_num{}, Low.get(Ticket.at()))
  +off = {Dist.bad(pays, Nt.Ins.goto{g, args}) : Nt.Ins}
  +say = {Ss.Slot.put(Code.slots(b), Ss.Slot.ticket(t), Ss.State.open{}, Rt.W(Nt.Wd.nil{}),
    Me.Tell.put(List.append(&2, Nt.Exp, Me.Last.go(), Me.Note.fork(t, Cd.Exp.u32(0))), Me.Entry.block(Exp.address(p), Exp.length(end), Cd.Exp.u32(0), Nil{}), c, p, end, Nat.add(11n, n), x => _ =>
      Low.put(Ticket.at(), Nt.Exp.op{Nt.Op.add{}, Low.get(Ticket.at()), Rt.N(1n)}, Low.put(Rest.at(), Rt.N(1n),
        Nt.Ins.set{Nt.Reg.next(), Rt.L(Nat.add(4n, n)), Ret.message(Nt.Exp.op{Nt.Op.at{}, p, end}, Rt.Sub(x, end))})))) : Nt.Ins}
  Sl.Fun.of(Nat.add(2n, n), Nt.Fn.rt{Code.offer(b, n, bs)}, Nat.add(4n, n), Rt.Lt(Rt.N(Open.most()), Low.get(Ticket.at()), off,
    Nt.Ins.cell{Nt.Cell.frame{}, Con{g, Con{Rt.L(Nat.add(3n, n)), args}}, Nt.Ins.let{Rt.Exp.free(y),
      Nt.Ins.let{Rt.Sub(Nt.Exp.op{Nt.Op.size{}, Nt.Exp.load{frame, 0n}, frame}, Rt.N(2n)), Ins.ensure(p, Nat.add(256n, Nat.mul(3n, Offer.words())), Nat.add(7n, n),
        Nt.Ins.store{z, 0n, Rt.L(Nat.add(1n, n)), Nt.Ins.store{z, 1n, Bl.Entry.offer(levels),
          Nt.Ins.call{Code.levels(b), [p, Rt.Plus(z, Rt.N(2n)), frame, levels, Rt.L(Nat.add(2n, n))],
            Nt.Ins.call{Bl.Code.next(Code.block(b)), [p, Rt.N(0n), Rt.L(Nat.add(8n, n)), z, Low.get(Most.at())],
              Rt.If1(Nt.Test.none{}, end, off, say)}}}})}}}))

# v, a, x, st: Rt.output (Runtime/impl.bend), but a request ends the step with a message
def Fun.output(+b: Nat, +y: Rt.Layout) -> Nt.Fun:
  +con = Pg.Program.name.con()
  +a = Rt.L(1n)
  +x = Rt.L(2n)
  +end = {Nt.Ins.store{Rt.A(0n), 0n, Nt.Exp.op{Nt.Op.slot{}, Nt.Exp.if{Nt.Test.eq{}, x, Rt.N(0n), Rt.A(0n), a}, x}, Nt.Ins.ret{Rt.L(3n)}} : Nt.Ins}
  +ask = {Nt.Ins.let{Rt.Plus(Nt.Exp.op{Nt.Op.at{}, a, x}, Rt.N(1n)), Ins.ensure(Rt.L(5n), 8n, 6n,
    Me.Tell.put(Me.Last.ask(), Me.Entry.request(Exp.address(a), Exp.length(x)), Code.codec(b), Rt.L(5n), Rt.N(0n), 7n, x1 => _ => Ret.message(Rt.L(5n), x1)))} : Nt.Ins}
  Rt.Def(Rt.Rt.output(), 4n, Rt.Ctor(Rt.L(0n), Rt.If.ctor(con, 2n, Rt.L(4n),
    Nt.Ins.let{Nt.Exp.field{con, Rt.L(4n), 0n}, Nt.Ins.let{Nt.Exp.field{con, Rt.L(4n), 1n},
      Nt.Ins.fix{Nt.Test.num{Nt.Num.word{8n}}, Rt.L(5n), Sl.Exp.any(), Rt.L(5n), Rt.Rt.byte(), [Rt.L(5n)],
        Nt.Ins.let{Nt.Exp.op{Nt.Op.at{}, a, x}, Rt.Lt(Rt.L(8n), Rt.Reg(Nt.Reg.end()), Rt.Output.put(),
          Nt.Ins.call{Rt.Rt.ensure(), [Rt.Plus(Rt.L(8n), Rt.N(1n))], Rt.If1(Nt.Test.none{}, Rt.L(9n), Ret.memory(), Rt.Output.put())})}}}},
    Rt.If.ctor(Pg.Program.name.nil(), 0n, Rt.L(4n), Rt.Eq(Rt.L(3n), Rt.W(Nt.Status.more()), ask, end), Ret.none()))))

# p, n: a step with the row in the n bytes at p
def Fun.run(b: Nat) -> Nt.Fun:
  Rt.Def(Rt.Rt.run(), 2n, Low.put(Word.at(), Rt.W(Nt.Wd.nil{}), Go.commands(b, Rt.N(0n))))

# Rt.turn (Runtime/impl.bend), then the mark
def Fun.turn(pays: Py.Pays) -> Nt.Fun:
  +k = Rt.W(Nt.Wd.ptr{Nt.Cell.frame{}, False{}, Rt.Bottom.frame(), False{}})
  Rt.Def(Rt.Rt.turn(), 1n, Nt.Ins.let{Rt.Reg(Nt.Reg.next()), Mark.set(Rt.N(Py.Pays.first(pays)), Rt.If1(Nt.Test.nil{}, Rt.L(1n), Rt.Go(Rt.Rt.start(), [Rt.L(0n), k]),
    Sl.Ins.app(False{}, Rt.L(1n), Rt.L(0n), k)))})

# Sites
# -----

# a frame function that can wait, with its name, its mask and the function of its cut
type Waiter is Data:
  Waiter{f: Nt.Fn, name: U32, mask: U32, first: Nt.Fn}

type Held is Data:
  Held{i: Nat, w: Waiter}

def Waits.find(ws: List<&2, Waiter>, +f: Nt.Fn) -> Maybe<&2, Waiter>:
  match ws:
    case Nil{}:
      None{}
    case Con{Waiter{+g, x, m, h}, rest}:
      Bool.pick(Maybe<&2, Waiter>, Nt.Fn.is_eq(f, g), Some{Waiter{g, x, m, h}}, Waits.find(rest, f))

def Held.add(+n: Nat, w: Maybe<&2, Waiter>, hs: List<&2, Held>) -> List<&2, Held>:
  match w:
    case Some{x}:
      Con{Held{n, x}, hs}
    case None{}:
      hs

def Helds.find(hs: List<&2, Held>, k: Maybe<&2, Nat>) -> Maybe<&2, Waiter>:
  match hs k:
    case Con{Held{+i, w}, rest} Some{+n}:
      Bool.pick(Maybe<&2, Waiter>, Nat.is_eq(i, n), Some{w}, Helds.find(rest, Some{n}))
    case _ _:
      None{}

# the frame that the words es are the cell of
def Frame.fn(t: Nt.Cell, es: List<&2, Nt.Exp>) -> Maybe<&2, Nt.Fn>:
  match t es:
    case Nt.Cell.frame{} Con{Nt.Exp.imm{Nt.Wd.hdr{_, f}}, _}:
      Some{f}
    case _ _:
      None{}

# the local that is the last of es
def Exps.last(es: List<&2, Nt.Exp>) -> Maybe<&2, Nat>:
  match es:
    case Con{Nt.Exp.loc{i}, Nil{}}:
      Some{i}
    case Con{_, rest}:
      Exps.last(rest)
    case Nil{}:
      None{}

# a call of g under a frame that can wait: an offer first
def Site.jump(ok: Bool, +b: Nat, +bs: Nat, w: Maybe<&2, Waiter>, +g: Nt.Fn, +es: List<&2, Nt.Exp>, +n: Nat) -> Nt.Ins:
  match ok w:
    case True{} Some{Waiter{_, x, m, h}}:
      Rt.Go(Code.offer(b, n, bs), List.append(&2, Nt.Exp, es, [Rt.W(Nt.Wd.hdr{Nat.add(2n, n), g}), Cd.Exp.u32(x), Cd.Exp.u32(m), Rt.W(Nt.Wd.fun{h})]))
    case _ _:
      Nt.Ins.jump{g, es}

# the code c with its sites. n: how many locals there are; hs: those that are frames that can wait
def Site.ins(c: Nt.Ins, +b: Nat, +bs: Nat, +ws: List<&2, Waiter>, +n: Nat, +hs: List<&2, Held>) -> Nt.Ins:
  match c:
    case Nt.Ins.let{e, d}:
      Nt.Ins.let{e, Site.ins(d, b, bs, ws, 1n+n, hs)}
    case Nt.Ins.if{o, x, y, h, m}:
      Nt.Ins.if{o, x, y, Site.ins(h, b, bs, ws, n, hs), Site.ins(m, b, bs, ws, n, hs)}
    case Nt.Ins.cell{+t, +es, d}:
      Nt.Ins.cell{t, es, Site.ins(d, b, bs, ws, 1n+n, Held.add(n, Maybe.bind(&2, Nt.Fn, Waiter, Frame.fn(t, es), f => Waits.find(ws, f)), hs))}
    case Nt.Ins.call{u, es, d}:
      Nt.Ins.call{u, es, Site.ins(d, b, bs, ws, 1n+n, hs)}
    case Nt.Ins.fix{o, x, y, a, u, es, d}:
      Nt.Ins.fix{o, x, y, a, u, es, Site.ins(d, b, bs, ws, 1n+n, hs)}
    case Nt.Ins.store{a, i, e, d}:
      Nt.Ins.store{a, i, e, Site.ins(d, b, bs, ws, n, hs)}
    case Nt.Ins.set{i, e, d}:
      Nt.Ins.set{i, e, Site.ins(d, b, bs, ws, n, hs)}
    case Nt.Ins.jump{g, +es}:
      +m = List.length(&2, Nt.Exp, es)
      Site.jump(Nat.is_lt(m, Args.most()), b, bs, Helds.find(hs, Exps.last(es)), g, es, m)
    case d:
      d

# whether the code c has a site
def Site.has(c: Nt.Ins, +ws: List<&2, Waiter>, +n: Nat, +hs: List<&2, Held>) -> Bool:
  match c:
    case Nt.Ins.let{e, d}:
      Site.has(d, ws, 1n+n, hs)
    case Nt.Ins.if{o, x, y, h, m}:
      Bool.or(Site.has(h, ws, n, hs), Site.has(m, ws, n, hs))
    case Nt.Ins.cell{+t, +es, d}:
      Site.has(d, ws, 1n+n, Held.add(n, Maybe.bind(&2, Nt.Fn, Waiter, Frame.fn(t, es), f => Waits.find(ws, f)), hs))
    case Nt.Ins.call{u, es, d}:
      Site.has(d, ws, 1n+n, hs)
    case Nt.Ins.fix{o, x, y, a, u, es, d}:
      Site.has(d, ws, 1n+n, hs)
    case Nt.Ins.store{a, i, e, d}:
      Site.has(d, ws, n, hs)
    case Nt.Ins.set{i, e, d}:
      Site.has(d, ws, n, hs)
    case Nt.Ins.jump{g, +es}:
      Bool.and(Nat.is_lt(List.length(&2, Nt.Exp, es), Args.most()), Maybe.is_some(&2, Waiter, Helds.find(hs, Exps.last(es))))
    case d:
      False{}

# functions, and the second codes of some
type Sited is Data:
  Sited{fs: List<&2, Nt.Fun>, gs: List<&2, Nt.Fun>}

def Sited.both(s: Sited, r: Sited) -> Sited:
  match s r:
    case Sited{fs, gs} Sited{fs2, gs2}:
      Sited{List.append(&2, Nt.Fun, fs, fs2), List.append(&2, Nt.Fun, gs, gs2)}

def Sited.add(s: Sited, +u: Nat, more: Nat -> Sited) -> Sited:
  match s:
    case Sited{fs, +gs}:
      Sited.both(Sited{fs, gs}, more(Nat.add(List.length(&2, Nt.Fun, gs), u)))

def Sited.all(s: Sited) -> List<&2, Nt.Fun>:
  match s:
    case Sited{fs, gs}:
      List.append(&2, Nt.Fun, fs, gs)

# h: a function that pushes first asks for the room of m, and has the code h when there is none. When there is room and
# only the mark is in the way, it goes on in its second code, the function k, which makes the offer
def Fun.site.if(ok: Bool, +f: Nt.Fn, +n: Nat, +m: Nt.Exp, h: Nt.Ins, +c: Nt.Ins, +k: Nt.Fn, b: Nat, bs: Nat, ws: List<&2, Waiter>) -> Sited:
  match ok:
    case True{}:
      Sited{[Nt.Fun{f, n, Rt.Lt(Rt.Reg(Nt.Reg.next()), m, Rt.Lt(Rt.Reg(Nt.Reg.lim()), m, h, Nt.Ins.jump{k, Sl.Exp.locs(n, 0n, Nil{})}), c)}], [Nt.Fun{k, n, Site.ins(c, b, bs, ws, n, Nil{})}]}
    case False{}:
      Sited{[Nt.Fun{f, n, Rt.Lt(Rt.Reg(Nt.Reg.lim()), m, h, c)}], Nil{}}

# k: the function of the second code
def Fun.site(x: Nt.Fun, k: Nt.Fn, b: Nat, bs: Nat, +ws: List<&2, Waiter>) -> Sited:
  match x:
    case Nt.Fun{f, +n, Nt.Ins.if{Nt.Test.lt{}, Nt.Exp.reg{1n}, m, h, +c}}:
      Fun.site.if(Site.has(c, ws, n, Nil{}), f, n, m, h, c, k, b, bs, ws)
    case y:
      Sited{[y], Nil{}}

# the functions fs of the home h, with second codes from the number u on
def Funs.site(fs: List<&2, Nt.Fun>, +h: Nt.Home, +u: Nat, +b: Nat, +bs: Nat, +ws: List<&2, Waiter>) -> Sited:
  match fs:
    case Nil{}:
      Sited{Nil{}, Nil{}}
    case Con{f, rest}:
      Sited.add(Fun.site(f, Nt.Home.fn(h, u), b, bs, ws), u, v => Funs.site(rest, h, v, b, bs, ws))

# Homes
# -----

# the frames that can wait, each with the function that takes the value of its call
def Cuts.waits(cs: List<&2, Cu.Cut>, +ns: Nm.Names) -> List<&2, Waiter>:
  match cs:
    case Nil{}:
      Nil{}
    case Con{Cu.Cut{+f, _, m, Fl.Block{g, _, _, _}}, rest}:
      Con{Waiter{f, Nm.Names.frame(ns, f), m, g}, Cuts.waits(rest, ns)}

type Homes is Data:
  Homes{hs: List<&2, Nt.Part>, bs: List<&2, Fl.Block>}

def Homes.con(p: Nt.Part, cs: List<&2, Cu.Cut>, more: Homes) -> Homes:
  match more:
    case Homes{hs, bs}:
      Homes{Con{p, hs}, List.append(&2, Fl.Block, Cu.Cuts.blocks(cs), bs)}

# b: the number of the first function of the role; bs: how many the writer and the reader of blocks have
type Role is Data:
  Role{b: Nat, bs: Nat, ns: Nm.Names}

def Home.role(+h: Nt.Home, +fs: List<&2, Nt.Fun>, +cs: List<&2, Cu.Cut>, r: Role, more: Homes) -> Homes:
  match r:
    case Role{b, bs, ns}:
      Homes.con(Nt.Part{h, Sited.all(Funs.site(fs, h, List.length(&2, Nt.Fun, fs), b, bs, Cuts.waits(cs, ns)))}, cs, more)

# the homes ps with their sites, and the new blocks, from the number u on
def Parts.role(~limits: Cfg.Limits, ps: List<&2, Fs.Part>, +u: Nat, +r: Role) -> Homes:
  match ps:
    case Nil{}:
      Homes{Nil{}, Nil{}}
    case Con{Fs.Part{h, +bs}, rest}:
      +cs = Cu.Blocks.cuts(bs, u, Cu.End.value{})
      Home.role(h, Sl.Home.funs(~limits, bs), cs, r, Parts.role(~limits, rest, Nat.add(List.length(&2, Cu.Cut, cs), u), r))

def Homes.parts(h: Homes, answer: Nt.Fun) -> List<&2, Nt.Part>:
  match h:
    case Homes{hs, bs}:
      Cu.Homes.role(hs, bs, answer)

# the runtime with the functions of a role in place of those that a program starts with and ends with
def Fun.role(f: Nt.Fun, +b: Nat, +y: Rt.Layout, pays: Py.Pays) -> Nt.Fun:
  match f:
    case Nt.Fun{Nt.Fn.rt{+i}, +n, +c}:
      Bool.pick(Nt.Fun, Nat.is_eq(i, Rt.Rt.run()), Fun.run(b), Bool.pick(Nt.Fun, Nat.is_eq(i, Rt.Rt.output()), Fun.output(b, y), Bool.pick(Nt.Fun, Nat.is_eq(i, Rt.Rt.turn()), Fun.turn(pays),
        Nt.Fun{Nt.Fn.rt{i}, n, Bool.pick(Nt.Ins, Nat.is_eq(i, Sl.Rt.done()), Mark.off(c), c)})))
    case g:
      g

def Runtime.role(fs: List<&2, Nt.Fun>, +b: Nat, +y: Rt.Layout, +pays: Py.Pays) -> List<&2, Nt.Fun>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{f, rest}:
      Con{Fun.role(f, b, y, pays), Runtime.role(rest, b, y, pays)}

def Funs.offers(n: Nat, +b: Nat, +bs: Nat, +y: Rt.Layout, +pays: Py.Pays) -> List<&2, Nt.Fun>:
  match n:
    case 0n:
      Nil{}
    case 1n+(+m):
      List.append(&2, Nt.Fun, Funs.offers(m, b, bs, y, pays), [Fun.offer(b, bs, y, pays, m)])

# y: the layout of the role, and s its slots
def Role.funs(+b: Nat, +y: Rt.Layout, +pays: Py.Pays, +s: Ss.Slots, collect: List<&2, Nt.Fun>, +blocks: List<&2, Nt.Fun>) -> List<&2, Nt.Fun>:
  List.append(&2, Nt.Fun, [Fun.commands(b, pays), Fun.act(b), Fun.input(b), Fun.levels(b), Fun.join(b, y, s), Fun.resume(b), Fun.settle(b, pays, s)],
    List.append(&2, Nt.Fun, Ss.Slots.funs(Code.slots(b), s), List.append(&2, Nt.Fun, collect,
      List.append(&2, Nt.Fun, Cm.Commands.funs(Cm.Ways{Code.reads(b), Code.codec(b), Code.block(b), Code.slots(b), s}),
        List.append(&2, Nt.Fun, Cd.Codec.funs(Code.codec(b)), List.append(&2, Nt.Fun, blocks, Funs.offers(Args.most(), b, List.length(&2, Nt.Fun, blocks), y, pays)))))))

def Main.of(~memory: Rt.Layout, ~limits: Cfg.Limits, ~pays: Py.Pays, st: List<&2, Nt.Fun>, ps: List<&2, Fs.Part>, +b: Nat, +ns: Nm.Names, +blocks: List<&2, Nt.Fun>) -> Rup.Source:
  +y = Ss.Layout.role(memory)
  Rup.Source{Runtime.role(Co.Runtime.funs(~(n => 0n), ~(c => Mark.off(c)), ~(u => n => a => Collect.on(u, n, a)), Code.collect(b), memory), b, y, pays),
    List.append(&2, Nt.Fun, st, Role.funs(b, y, pays, Ss.Slots.of(memory), Co.Collect.funs(Code.collect(b), memory), blocks)), Homes.parts(Parts.role(~limits, ps, 0n, Role{b, List.length(&2, Nt.Fun, blocks), ns}), Fun.answer(b, Ss.Slots.of(memory)))}

def Main.with(~memory: Rt.Layout, ~limits: Cfg.Limits, ~pays: Py.Pays, st: List<&2, Nt.Fun>, ps: List<&2, Fs.Part>, +b: Nat, +ns: Nm.Names, few: Bool) -> Maybe<&2, Rup.Source>:
  match few:
    case True{}:
      Some{Main.of(~memory, ~limits, ~pays, st, ps, b, ns, Bl.Block.funs(Code.block(b), ns, Bl.No()))}
    case False{}:
      None{}

# the main of p that offers calls; none when p has too many names, or one that a role needs
def Prog.main(~memory: Rt.Layout, ~limits: Cfg.Limits, ~pays: Py.Pays, +p: Fs.Prog) -> Maybe<&2, Rup.Source>:
  match p:
    case Fs.Prog{+st, +ps}:
      +ss = Sl.Home.funs(~limits, st)
      +ns = Nm.Prog.names(Fs.Prog{st, ps})
      Main.with(~memory, ~limits, ~pays, ss, ps, Nat.add(Rt.Rt.start(), List.length(&2, Nt.Fun, ss)), ns, Cu.Parts.are_apart(ps) && Nm.Names.are_few(ns))
