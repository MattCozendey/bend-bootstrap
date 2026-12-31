import Base
import ../../shared/outcome.bend as Oc
import ../../../Shared/shared.bend as Sd
import ./shared/shared/syntax.bend as Sx
import ./shared/shared/tree.bend as Tr
import ./shared/memory.bend as Mm
import ./shared/lane.bend as Ln
import ./shared/dispatch.bend as Ds
import ./shared/decode.bend as De
import ./shared/valid.bend as Va

# Spirv
# =====
#
# SPIR-V 1.6 (revision 9) as Vulkan uses it (README 3.2): the part of it that our compiler
# writes, how the host runs it, and what a driver decides that the specs leave open.
#
# What the model does not cover is unsupported, and so is each run whose behavior the specs
# leave undefined: a read or a write outside of a buffer, a shift by the width or more, a
# division by 0, a data race. A real driver may then do
# anything, also give a wrong result, so a program must never come there, whether or not it has
# a result.
#
# The program
# -----------
#
# The bytes of a program are words of 32 bits, the lowest byte first: how many modules it has,
# how many words each has, the modules, then the code: words that only the program understands.
# Each module is a SPIR-V module of its own, with one compute shader "main", which says how many
# lanes a group has, and these storage buffers in the descriptor set 0:
#
#   0  control     the words below, then the program's own state between dispatches
#   1  memory      its cells
#   2  arrays      its memory of arrays
#   3  code        the code, as the program has it
#
# The host starts with a page in 0 and with none in 1 and 2. A page has 2^16 bytes, and all of
# them are 0 when the host gives it. The host dispatches the module that control names, waits for
# the end of all its lanes, does what the status asks for, sets the status to 0 and dispatches
# again:
#
#   word 0  status   0 go on; 1 put the input, or the next response, at the address a, which has
#                    room for n bytes: the host puts it there only when it fits;
#                    2 the end, with the n bytes at a; 3 a request, the n bytes at a;
#                    4 the buffer a, which is no 3, needs n more pages; 5 no more memory; 6 no result;
#                    7 is the module a ready?
#   word 1  module   the module to dispatch next
#   word 2  turns    from the host: how many turns each lane may take, less 1
#   word 3  a
#   word 4  n        from the host too: after status 1, how many bytes the input or the response
#                    has; after status 4, how many pages the buffer now has: as before when the
#                    host refuses, else at least what the program needs; after status 7, 1 when
#                    the module is ready, else 0
#
# An address is a multiple of 4, in the buffer 1. The host fills the last word that it writes
# with 0.
#
# The module 0 is ready at the start. The host may build each other one when the program first
# asks for it, and a driver that refuses it is one for which it is never ready. A program may
# dispatch a module without asking: the host then waits until it is ready, and the driver may
# refuse the program there.
#
# Memory
# ------
#
# Only the program uses its memory; the host reads and writes no more than the input, the
# requests, the responses and the output. So the two never need one memory that both can
# reach. How much more than n pages the host gives is its own choice: all that there is at the
# first request, or a little at each one. The program is the same for both.
#
# Lanes
# -----
#
# Each dispatch runs all the lanes of as many groups as the host chose for that dispatch. A lane
# knows its number and how many there are. The lanes take their steps one at a time, and the
# driver chooses at each step which lane is next. The specs promise no lane that another one
# goes on, so a lane that waits for another may use up its turns.
#
# Two lanes may touch one word in one dispatch in these ways, else it is a data race:
#   - both read it
#   - both use an atomic that reads and writes it at once
#   - the one touches it before such an atomic, and the other after an atomic that saw it, by
#     itself or through others in between
# Each such atomic acquires and releases, makes available and visible, for the memory of the
# storage buffers and the scope QueueFamily, which is all the lanes of a dispatch, and each other
# read or write is non-private. No two variables are bound to one buffer: the specs order two
# atomics on one word only when both reach it by one binding. The memory model of Vulkan has
# weaker atomics too, which steps one at a time do not describe; they are not covered, nor is a
# compare and exchange, which only reads when it fails. With these alone, each run without a data
# race that the specs allow is one of steps one at a time.
#
# A turn
# ------
#
# A driver kills a dispatch that takes too long. So a module has one loop, which counts its
# turns, and a turn runs no instruction twice. The host says before each dispatch how many
# turns each lane may take, by what it measured, and a lane that takes more steps than these
# turns times the words of its module is unsupported. So no program can hang a driver, also
# not one without a result.

# what a driver decides, and the host by what the driver allows: the most pages that it gives
# each buffer, which are never more than 65535, as Vulkan counts the bytes of one in 32 bits;
# its answers to the requests for pages, in order (None refuses, and Some gives so many pages
# more than the program needs, as far as the most pages allow; past the list, it gives what the
# program needs); whether it accepts the modules and the code, which it may refuse
# for their size; the list of (turns per lane less 1, groups less 1, whether a module
# that the program asks for just before is ready) for successive dispatches, past which none is;
# a default group count less 1 (past the list, one turn); and at each step, which of the lanes that have
# not ended is next (modulo how many these are; past the list, the first of them). A run of f
# steps reads at most f of each list, so a claim that holds for all lists at one f holds for
# every driver
type Spirv.Round is Data:
  Spirv.Round{turns: Nat, groups: Word(16n), ready: Bool}

type Spirv.Driver is Data:
  Spirv.Driver{pages: Word(64n), grows: List<&2, Maybe<&2, Nat>>, accepts: Bool,
    rounds: List<&2, Spirv.Round>, groups: Word(16n), order: List<&2, Nat>}

def Spirv.Driver.pages(d: Spirv.Driver) -> Word(64n):
  match d:
    case Spirv.Driver{m, _, _, _, _, _}:
      m

def Spirv.Driver.groups(d: Spirv.Driver) -> Word(16n):
  match d:
    case Spirv.Driver{_, _, _, _, k, _}:
      k

# the bytes of m pages, or of 65535: the most that a buffer has
def Spirv.memory(m: Word(64n)) -> Nat:
  Nat.mul(65536n, Nat.min(Word.to_nat(64n, m), 65535n))

# whether no answer is a refusal
def Spirv.grants(gs: List<&2, Maybe<&2, Nat>>) -> Bool:
  match gs:
    case Nil{}:
      True{}
    case Con{None{}, _}:
      False{}
    case Con{Some{_}, rest}:
      Spirv.grants(rest)

# whether the driver accepts the modules and grants each request within its pages
def Spirv.Driver.is_open(d: Spirv.Driver) -> Bool:
  match d:
    case Spirv.Driver{_, gs, ok, _, _, _}:
      ok && Spirv.grants(gs)

# Programs
# --------

# a module of a program: as it is, and as its lanes use it
type Spirv.Part is Data:
  Spirv.Part{m: Sx.Module, c: Ln.Code}

# the words that the bytes are, when their number is a multiple of 4
def Spirv.words(bs: List<&2, Word(8n)>) -> Maybe<&2, List<&2, U32>>:
  match bs:
    case Nil{}:
      Some{Nil{}}
    case Con{a, Con{b, Con{c, Con{d, rest}}}}:
      Maybe.map(&2, List<&2, U32>, List<&2, U32>, ws => Con{U32{Sd.Word.cat(8n, 24n, a, Sd.Word.cat(8n, 16n, b, Sd.Word.cat(8n, 8n, c, d)))}, ws},
        Spirv.words(rest))
    case _:
      None{}

# whether each variable of a buffer has one of the bindings 0 to 3
def Spirv.are_bound(ns: List<&2, U32>) -> Bool:
  match ns:
    case Nil{}:
      True{}
    case Con{n, rest}:
      U32.is_lt(n, 4) && Spirv.are_bound(rest)

def Spirv.globals(m: Sx.Module) -> List<&2, Sx.Global>:
  match m:
    case Sx.Module{_, _, _, _, _, gs, _}:
      gs

# the module of the words, whose entry point is "main"
def Spirv.part(+ws: List<&2, U32>) -> Maybe<&2, Spirv.Part>:
  Bool.pick(Maybe<&2, Spirv.Part>, Va.Module.is_valid(ws, [1852399981, 0]),
    Maybe.bind(&2, Sx.Module, Spirv.Part, De.Module.decode(ws, [1852399981, 0]),
      +m => Bool.pick(Maybe<&2, Spirv.Part>, Spirv.are_bound(Va.Globals.bindings(Spirv.globals(m))), Some{Spirv.Part{m, Ds.Code.of(m)}}, None{})), None{})

# the modules of a program and its code
type Spirv.Program is Data:
  Spirv.Program{ps: List<&2, Spirv.Part>, code: List<&2, U32>}

def Spirv.parts.con(p: Maybe<&2, Spirv.Part>, ps: Maybe<&2, Spirv.Program>) -> Maybe<&2, Spirv.Program>:
  match p ps:
    case Some{x} Some{Spirv.Program{xs, code}}:
      Some{Spirv.Program{Con{x, xs}, code}}
    case _ _:
      None{}

# whether ws, past n words, has at most 1073725440 words in all (the code buffer limit)
def Spirv.few.go(ws: List<&2, U32>, few: Bool, +n: U32) -> Bool:
  match ws few:
    case Con{_, rest} True{}:
      Spirv.few.go(rest, U32.is_lt(n, 1073725440), U32.inc(n))
    case Nil{} True{}:
      True{}
    case _ False{}:
      False{}

# the modules with these numbers of words, which ws starts with; the others are the code
def Spirv.parts(ns: List<&2, U32>, +ws: List<&2, U32>) -> Maybe<&2, Spirv.Program>:
  match ns:
    case Nil{}:
      Bool.pick(Maybe<&2, Spirv.Program>, Spirv.few.go(ws, True{}, 0), Some{Spirv.Program{Nil{}, ws}}, None{})
    case Con{+n, rest}:
      Spirv.parts.con(Spirv.part(List.take(&2, U32, ws, U32.to_nat(n))), Spirv.parts(rest, List.drop(&2, U32, ws, U32.to_nat(n))))

def Spirv.program(ws: List<&2, U32>) -> Maybe<&2, Spirv.Program>:
  match ws:
    case Con{+n, +rest}:
      Spirv.parts(List.take(&2, U32, rest, U32.to_nat(n)), List.drop(&2, U32, rest, U32.to_nat(n)))
    case Nil{}:
      None{}

# The host
# --------

# the run between two steps: the lanes of a dispatch and the module that they run; what the driver has not decided yet; the
# input and the responses that the program has not asked for, and its requests, the last first
type Spirv.State is Data:
  Spirv.State{r: Ds.Run, c: Ln.Code, order: List<&2, Nat>, rounds: List<&2, Spirv.Round>, grows: List<&2, Maybe<&2, Nat>>,
    ins: List<&2, List<&2, Word(8n)>>, reqs: List<&2, List<&2, Word(8n)>>}

type Spirv.Next is Data:
  Spirv.Next.go{s: Spirv.State}
  Spirv.Next.end{o: Oc.Outcome}

# what does not change in a run: the modules, the default number of groups and the most pages of a buffer
type Spirv.Host is Data:
  Spirv.Host{ps: List<&2, Spirv.Part>, groups: U32, most: U32}

def Spirv.bad() -> Spirv.Next:
  Spirv.Next.end{Oc.Outcome.unsupported{}}

def Spirv.or_bad(n: Maybe<&2, Spirv.Next>) -> Spirv.Next:
  Maybe.default(&2, Spirv.Next, n, Spirv.bad())

# the word n of control
def Spirv.control(bs: Mm.Buffers, n: U32) -> U32:
  Maybe.default(&2, U32, Maybe.map(&2, Mm.Buffer, U32, b => U32{Mm.Buffer.word(b, n)}, Mm.Buffers.at(bs, 0)), 0)

def Spirv.with_word(b: Mm.Buffer, n: U32, x: U32) -> Mm.Buffer:
  match x:
    case U32{w}:
      Mm.Buffer.with_word(b, n, w)

def Spirv.with_control(+bs: Mm.Buffers, n: U32, x: U32) -> Mm.Buffers:
  Maybe.default(&2, Mm.Buffers, Maybe.map(&2, Mm.Buffer, Mm.Buffers, b => Mm.Buffers.with(bs, 0, Spirv.with_word(b, n, x)), Mm.Buffers.at(bs, 0)), bs)

# how many turns a dispatch has, less 1
def Spirv.turn(ts: List<&2, Spirv.Round>) -> Nat:
  match ts:
    case Nil{}:
      0n
    case Con{Spirv.Round{t, _, _}, _}:
      t

def Spirv.groups(ts: List<&2, Spirv.Round>, fallback: U32) -> U32:
  match ts:
    case Nil{}:
      fallback
    case Con{Spirv.Round{_, k, _}, _}:
      U32.inc(U32{Sd.Word.pad(16n, 16n, k)})

# what the host says when the program asks for a module
def Spirv.ready(ts: List<&2, Spirv.Round>) -> U32:
  match ts:
    case Con{Spirv.Round{_, _, True{}}, _}:
      1
    case _:
      0

def Spirv.rest(-A: Data, xs: List<&2, A>) -> List<&2, A>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{_, rest}:
      rest

def Spirv.Part.start(p: Spirv.Part, groups: U32, +t: Nat, bs: Mm.Buffers, order: List<&2, Nat>, rounds: List<&2, Spirv.Round>, grows: List<&2, Maybe<&2, Nat>>,
  ins: List<&2, List<&2, Word(8n)>>, reqs: List<&2, List<&2, Word(8n)>>) -> Spirv.Next:
  match p:
    case Spirv.Part{+m, +c}:
      Spirv.Next.go{Spirv.State{Ds.Run.new(m, c, Sx.Three{groups, 1, 1}, Nat.mul(1n+t, Sx.Module.words(m)), Spirv.with_control(bs, 2, U32.from_nat(t))),
        c, order, rounds, grows, ins, reqs}}

# the next dispatch, of the module that control names, with the status 0
def Spirv.dispatch(h: Spirv.Host, +bs: Mm.Buffers, order: List<&2, Nat>, +rounds: List<&2, Spirv.Round>, grows: List<&2, Maybe<&2, Nat>>,
  ins: List<&2, List<&2, Word(8n)>>, reqs: List<&2, List<&2, Word(8n)>>) -> Spirv.Next:
  match h:
    case Spirv.Host{ps, groups, _}:
      +m = Spirv.control(bs, 1)
      Bool.pick(Spirv.Next, U32.is_lt(m, 65536), Spirv.or_bad(Maybe.map(&2, Spirv.Part, Spirv.Next,
        p => Spirv.Part.start(p, Spirv.groups(rounds, groups), Spirv.turn(rounds), Spirv.with_control(bs, 0, 0), order, Spirv.rest(Spirv.Round, rounds), grows, ins, reqs),
        List.get(&2, Spirv.Part, ps, U32.to_nat(m)))), Spirv.bad())

# the bytes of the words, n of them from the word at on
def Spirv.bytes(n: Nat, +at: U32, +b: Mm.Buffer) -> List<&2, Word(8n)>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      +w = Mm.Buffer.word(b, at)
      +l = Sd.Word.low(16n, 16n, w)
      +h = Sd.Word.high(16n, 16n, w)
      Con{Sd.Word.low(8n, 8n, l), Con{Sd.Word.high(8n, 8n, l), Con{Sd.Word.low(8n, 8n, h), Con{Sd.Word.high(8n, 8n, h), Spirv.bytes(p, U32.inc(at), b)}}}}

# whether the n bytes from a on are in the buffer, and start a word
def Spirv.has(b: Mm.Buffer, +a: U32, +n: U32) -> Bool:
  +size = Mm.Buffer.size(b)
  Ln.U32.fits(a, 3) && Bool.not(U32.is_lt(size, Ln.U32.div4(a)))
    && Bool.not(U32.is_lt(U32.mul(U32.sub(size, Ln.U32.div4(a)), 4), n))

def Spirv.read(+b: Mm.Buffer, +a: U32, +n: U32) -> Maybe<&2, List<&2, Word(8n)>>:
  Bool.pick(Maybe<&2, List<&2, Word(8n)>>, Spirv.has(b, a, n),
    Some{List.take(&2, Word(8n), Spirv.bytes(U32.to_nat(Ln.U32.div4(U32.add(n, 3))), Ln.U32.div4(a), b), U32.to_nat(n))}, None{})

# the n bytes at a in the memory
def Spirv.said(bs: Mm.Buffers, +a: U32, +n: U32) -> Maybe<&2, List<&2, Word(8n)>>:
  Maybe.bind(&2, Mm.Buffer, List<&2, Word(8n)>, Mm.Buffers.at(bs, 1), b => Spirv.read(b, a, n))

def Spirv.write(xs: List<&2, Word(8n)>, +at: U32, b: Mm.Buffer) -> Mm.Buffer:
  match xs:
    case Nil{}:
      b
    case Con{x, Nil{}}:
      Mm.Buffer.with_word(b, at, Sd.Word.pad(8n, 24n, x))
    case Con{x, Con{y, Nil{}}}:
      Mm.Buffer.with_word(b, at, Sd.Word.pad(16n, 16n, Sd.Word.cat(8n, 8n, x, y)))
    case Con{x, Con{y, Con{z, Nil{}}}}:
      Mm.Buffer.with_word(b, at, Sd.Word.pad(24n, 8n, Sd.Word.cat(8n, 16n, x, Sd.Word.cat(8n, 8n, y, z))))
    case Con{x, Con{y, Con{z, Con{t, rest}}}}:
      Spirv.write(rest, U32.inc(at), Mm.Buffer.with_word(b, at, Sd.Word.cat(8n, 24n, x, Sd.Word.cat(8n, 16n, y, Sd.Word.cat(8n, 8n, z, t)))))

# the pages of a buffer
def Spirv.pages(b: Mm.Buffer) -> U32:
  U32.div(Mm.Buffer.size(b), 16384)

# the smaller number
def Spirv.least(a: Nat, b: Nat) -> Nat:
  match a b:
    case 1n+p 1n+q:
      1n+Spirv.least(p, q)
    case _ _:
      0n

# how many pages a buffer with old of them has after the program asked for n more: x is how many more than n the driver gives,
# or its refusal
def Spirv.grown(x: Maybe<&2, Nat>, +old: U32, +n: U32, +most: U32) -> U32:
  match x:
    case None{}:
      old
    case Some{k}:
      +room = U32.sub(most, old)
      Bool.pick(U32, U32.is_le(old, most),
        Bool.pick(U32, U32.is_lt(room, n), old, U32.add(old, U32.add(n, U32.from_nat(Spirv.least(k, U32.to_nat(U32.sub(room, n))))))),
        old)

# the answer of the driver to a request for pages: past the list, what the program needs
def Spirv.answer(gs: List<&2, Maybe<&2, Nat>>) -> Maybe<&2, Nat>:
  match gs:
    case Nil{}:
      Some{0n}
    case Con{x, _}:
      x

def Spirv.with_pages(+bs: Mm.Buffers, +a: U32, b: Mm.Buffer, +n: U32) -> Mm.Buffers:
  match b:
    case Mm.Buffer{_, ws, cs}:
      Spirv.with_control(Mm.Buffers.with(bs, a, Mm.Buffer{U32.mul(n, 16384), ws, cs}), 4, n)

def Spirv.grow(+bs: Mm.Buffers, +a: U32, +n: U32, x: Maybe<&2, Nat>, most: U32) -> Maybe<&2, Mm.Buffers>:
  Bool.pick(Maybe<&2, Mm.Buffers>, U32.is_lt(a, 3),
    Maybe.map(&2, Mm.Buffer, Mm.Buffers, +b => Spirv.with_pages(bs, a, b, Spirv.grown(x, Spirv.pages(b), n, most)), Mm.Buffers.at(bs, a)), None{})

# the input or the next response, put at a when it fits in n bytes; word 4 of control says how many it has
def Spirv.put(+bs: Mm.Buffers, +a: U32, n: U32, +xs: List<&2, Word(8n)>) -> Maybe<&2, Mm.Buffers>:
  +k = U32.from_nat(List.length(&2, Word(8n), xs))
  +cs = Spirv.with_control(bs, 4, k)
  Bool.pick(Maybe<&2, Mm.Buffers>, U32.is_lt(n, k), Some{cs},
    Maybe.bind(&2, Mm.Buffer, Mm.Buffers, Mm.Buffers.at(cs, 1), +b => Bool.pick(Maybe<&2, Mm.Buffers>, Spirv.has(b, a, k),
      Some{Mm.Buffers.with(cs, 1, Spirv.write(xs, Ln.U32.div4(a), b))}, None{})))

# whether n bytes are too few for the input: then the program asks for it again
def Spirv.is_short(xs: List<&2, Word(8n)>, n: U32) -> Bool:
  U32.is_lt(n, U32.from_nat(List.length(&2, Word(8n), xs)))

# whether n bytes fit in a 32-bit length
def Spirv.input.fits(+n: Nat) -> Bool:
  Nat.is_eq(U32.to_nat(U32.from_nat(n)), n)

def Spirv.input.if(ok: Bool, +xs: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, h: Spirv.Host, +bs: Mm.Buffers, +a: U32, +n: U32, order: List<&2, Nat>, rounds: List<&2, Spirv.Round>,
  grows: List<&2, Maybe<&2, Nat>>, reqs: List<&2, List<&2, Word(8n)>>) -> Spirv.Next:
  match ok:
    case True{}:
      Spirv.or_bad(Maybe.map(&2, Mm.Buffers, Spirv.Next, cs => Spirv.dispatch(h, cs, order, rounds, grows,
        Bool.pick(List<&2, List<&2, Word(8n)>>, Spirv.is_short(xs, n), Con{xs, rest}, rest), reqs), Spirv.put(bs, a, n, xs)))
    case False{}:
      Spirv.Next.end{Oc.Outcome.out_of_memory{}}

def Spirv.input(+ins: List<&2, List<&2, Word(8n)>>, h: Spirv.Host, +bs: Mm.Buffers, +a: U32, +n: U32, order: List<&2, Nat>, rounds: List<&2, Spirv.Round>,
  grows: List<&2, Maybe<&2, Nat>>, reqs: List<&2, List<&2, Word(8n)>>) -> Spirv.Next:
  match ins:
    case Nil{}:
      Spirv.Next.end{Oc.Outcome.yield{List.reverse(&2, List<&2, Word(8n)>, reqs)}}
    case Con{+xs, +rest}:
      Spirv.input.if(Spirv.input.fits(List.length(&2, Word(8n), xs)), xs, rest, h, bs, a, n, order, rounds, grows, reqs)

def Spirv.Host.most(h: Spirv.Host) -> U32:
  match h:
    case Spirv.Host{_, _, m}:
      m

# what the host does for the status s, after a dispatch
def Spirv.serve(s: U32, +h: Spirv.Host, +bs: Mm.Buffers, +a: U32, +n: U32, order: List<&2, Nat>, +rounds: List<&2, Spirv.Round>, +grows: List<&2, Maybe<&2, Nat>>,
  ins: List<&2, List<&2, Word(8n)>>, +reqs: List<&2, List<&2, Word(8n)>>) -> Spirv.Next:
  match s:
    case 0:
      Spirv.dispatch(h, bs, order, rounds, grows, ins, reqs)
    case 1:
      Spirv.input(ins, h, bs, a, n, order, rounds, grows, reqs)
    case 2:
      Spirv.or_bad(Maybe.map(&2, List<&2, Word(8n)>, Spirv.Next,
        out => Spirv.Next.end{Oc.Outcome.halt{List.reverse(&2, List<&2, Word(8n)>, reqs), out}}, Spirv.said(bs, a, n)))
    case 3:
      Spirv.or_bad(Maybe.map(&2, List<&2, Word(8n)>, Spirv.Next, q => Spirv.dispatch(h, bs, order, rounds, grows, ins, Con{q, reqs}), Spirv.said(bs, a, n)))
    case 4:
      Spirv.or_bad(Maybe.map(&2, Mm.Buffers, Spirv.Next, cs => Spirv.dispatch(h, cs, order, rounds, Spirv.rest(Maybe<&2, Nat>, grows), ins, reqs),
        Spirv.grow(bs, a, n, Spirv.answer(grows), Spirv.Host.most(h))))
    case 5:
      Spirv.Next.end{Oc.Outcome.out_of_memory{}}
    case 6:
      Spirv.Next.end{Oc.Outcome.no_result{}}
    case 7:
      Spirv.dispatch(h, Spirv.with_control(bs, 4, Spirv.ready(rounds)), order, rounds, grows, ins, reqs)
    case _:
      Spirv.bad()

# The run
# -------

# a step of the lane that the order chooses, or of the first one
def Spirv.lane(+ls: List<&2, Ln.Lane>, bs: Mm.Buffers, +c: Ln.Code, order: List<&2, Nat>, rounds: List<&2, Spirv.Round>, grows: List<&2, Maybe<&2, Nat>>,
  ins: List<&2, List<&2, Word(8n)>>, reqs: List<&2, List<&2, Word(8n)>>) -> Spirv.Next:
  match order:
    case Nil{}:
      Spirv.Next.go{Spirv.State{Ds.Run.first(Ds.Run.on{ls, bs}, c), c, Nil{}, rounds, grows, ins, reqs}}
    case Con{o, rest}:
      Spirv.Next.go{Spirv.State{Ds.Run.step(Ds.Run.on{ls, bs}, c, Nat.mod(o, List.length(&2, Ln.Lane, ls))), c, rest, rounds, grows, ins, reqs}}

# one step: of a lane, or of the host when no lane is left
def Spirv.step(s: Spirv.State, h: Spirv.Host) -> Spirv.Next:
  match s:
    case Spirv.State{r, +c, order, rounds, grows, ins, reqs}:
      match r:
        case Ds.Run.unsupported{}:
          Spirv.bad()
        case Ds.Run.on{ls, +bs}:
          match ls:
            case Nil{}:
              Spirv.serve(Spirv.control(bs, 0), h, bs, Spirv.control(bs, 3), Spirv.control(bs, 4), order, rounds, grows, ins, reqs)
            case Con{l, more}:
              Spirv.lane(Con{l, more}, bs, c, order, rounds, grows, ins, reqs)

def Spirv.go(f: Nat, n: Spirv.Next, +h: Spirv.Host) -> Oc.Outcome:
  match f n:
    case _ Spirv.Next.end{o}:
      o
    case 0n Spirv.Next.go{_}:
      Oc.Outcome.not_done{}
    case 1n+p Spirv.Next.go{s}:
      Spirv.go(p, Spirv.step(s, h), h)

# the most pages that a buffer has: 65535, or fewer
def Spirv.most(+m: Word(64n)) -> U32:
  Bool.pick(U32, Sd.Word.is_zero(48n, Sd.Word.high(16n, 48n, m)), U32{Sd.Word.pad(16n, 16n, Sd.Word.low(16n, 48n, m))}, 65535)

def Spirv.tree(ws: List<&2, U32>, +at: U32, t: Tr.Tree<Word(32n)>) -> Tr.Tree<Word(32n)>:
  match ws:
    case Nil{}:
      t
    case Con{U32{w}, rest}:
      Spirv.tree(rest, U32.inc(at), Tr.Tree.set(Word(32n), t, at, w))

# a buffer of so many words, of which these are the first ones
def Spirv.buffer(size: U32, ws: List<&2, U32>) -> Mm.Buffer:
  Mm.Buffer{size, Spirv.tree(ws, 0, Tr.Tree.none{}), Tr.Tree.none{}}

def Spirv.first(+code: List<&2, U32>) -> Mm.Buffers:
  Mm.Buffers.with(Mm.Buffers.with(Mm.Buffers.with(Mm.Buffers.with(Mm.Buffers{Tr.Tree.none{}},
    0, Spirv.buffer(16384, Nil{})), 1, Spirv.buffer(0, Nil{})), 2, Spirv.buffer(0, Nil{})), 3, Spirv.buffer(U32.from_nat(List.length(&2, U32, code)), code))

def Spirv.start(p: Maybe<&2, Spirv.Program>, ok: Bool, f: Nat, +groups: U32, +most: U32, order: List<&2, Nat>, rounds: List<&2, Spirv.Round>,
  grows: List<&2, Maybe<&2, Nat>>, ins: List<&2, List<&2, Word(8n)>>) -> Oc.Outcome:
  match p ok:
    case None{} _:
      Oc.Outcome.unsupported{}
    case Some{_} False{}:
      Oc.Outcome.refused{}
    case Some{Spirv.Program{+xs, code}} True{}:
      Spirv.go(f, Spirv.dispatch(Spirv.Host{xs, groups, most}, Spirv.first(code), order, rounds, grows, ins, Nil{}), Spirv.Host{xs, groups, most})

# at most f steps of the program w, on the input i and the responses rs
def Spirv.run(f: Nat, w: List<&2, Word(8n)>, i: List<&2, Word(8n)>, rs: List<&2, List<&2, Word(8n)>>, d: Spirv.Driver) -> Oc.Outcome:
  match d:
    case Spirv.Driver{m, grows, ok, rounds, groups, order}:
      Spirv.start(Maybe.bind(&2, List<&2, U32>, Spirv.Program, Spirv.words(w), ws => Spirv.program(ws)), ok, f, U32.inc(U32{Sd.Word.pad(16n, 16n, groups)}),
        Spirv.most(m), order, rounds, grows, Con{i, rs})
