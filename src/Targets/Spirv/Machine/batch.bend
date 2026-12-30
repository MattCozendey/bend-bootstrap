import Base
import ../../shared/outcome.bend as Oc
import ../Model/impl.bend as Sv
import ../Model/shared/memory.bend as Mm
import ../Model/shared/lane.bend as Ln
import ../Model/shared/dispatch.bend as Ds
import ../Model/shared/shared/syntax.bend as Sx
import ./impl.bend as Ma

# Independent sessions of a single linked program, in one model dispatch.
# Each session owns the same address range in its control, heap and array
# buffers. A page grant makes part of that range available to the program.
# The code buffer is shared and read only.

def Bytes() -> Data:
  List<&2, Word(8n)>

def Messages() -> Data:
  List<&2, Bytes()>

type Job is Data:
  Job.live{inputs: Messages(), requests: Messages()}
  Job.done{out: Oc.Outcome}

type Reply is Data:
  Reply{job: Job, bs: Mm.Buffers}

def Resume(job: Job, at: U32, bs: Mm.Buffers) -> Reply:
  Reply{job, Sv.Spirv.with_control(bs, at, 0)}

# Control words 13 through 15 are the page counts of the three slices.
def Pages(+at: U32, b: U32) -> U32:
  U32.add(at, U32.add(13, b))

def Grow(ok: Bool, +at: U32, b: U32, n: U32, most: U32, job: Job, +bs: Mm.Buffers) -> Reply:
  match ok:
    case False{}:
      Reply{Job.done{Oc.Outcome.unsupported{}}, bs}
    case True{}:
      +k = Pages(at, b)
      +pages = Sv.Spirv.grown(Some{0n}, Sv.Spirv.control(bs, k), n, most)
      Resume(job, at, Sv.Spirv.with_control(Sv.Spirv.with_control(bs, k, pages), U32.add(at, 4), pages))

# Check the lane-relative byte range before adding the physical offset.
def Has(bs: Mm.Buffers, at: U32, a: U32, n: U32) -> Bool:
  Sv.Spirv.has(Sv.Spirv.buffer(U32.mul(Sv.Spirv.control(bs, Pages(at, 1)), 16384), Nil{}), a, n)

def Write(fits: Bool, mem: Maybe<&2, Mm.Buffer>, +at: U32, a: U32, xs: Bytes(), job: Job, bs: Mm.Buffers) -> Reply:
  match fits mem:
    case True{} Some{b}:
      Resume(job, at, Mm.Buffers.with(bs, 1, Sv.Spirv.write(xs, U32.add(at, Ln.U32.div4(a)), b)))
    case _ _:
      Reply{Job.done{Oc.Outcome.unsupported{}}, bs}

def Send(valid: Bool, short: Bool, +at: U32, +a: U32, +k: U32, +xs: Bytes(), ins: Messages(), rs: Messages(), bs: Mm.Buffers) -> Reply:
  match valid short:
    case False{} _:
      Reply{Job.done{Oc.Outcome.out_of_memory{}}, bs}
    case True{} True{}:
      Resume(Job.live{Con{xs, ins}, rs}, at, Sv.Spirv.with_control(bs, U32.add(at, 4), k))
    case True{} False{}:
      +cs = Sv.Spirv.with_control(bs, U32.add(at, 4), k)
      Write(Has(cs, at, a, k), Mm.Buffers.at(cs, 1), at, a, xs, Job.live{ins, rs}, cs)

def Input(at: U32, a: U32, n: U32, ins: Messages(), rs: Messages(), bs: Mm.Buffers) -> Reply:
  match ins:
    case Nil{}:
      Reply{Job.done{Oc.Outcome.yield{List.reverse(&2, Bytes(), rs)}}, bs}
    case Con{+xs, rest}:
      +len = List.length(&2, Word(8n), xs)
      +k = U32.from_nat(len)
      Send(Sv.Spirv.input.fits(len), U32.is_lt(n, k), at, a, k, xs, rest, rs, bs)

def Read(ok: Bool, at: U32, a: U32, n: U32, bs: Mm.Buffers) -> Maybe<&2, Bytes()>:
  match ok:
    case True{}:
      Sv.Spirv.said(bs, U32.add(U32.mul(at, 4), a), n)
    case False{}:
      None{}

def Output(out: Maybe<&2, Bytes()>, halt: Bool, at: U32, ins: Messages(), rs: Messages(), bs: Mm.Buffers) -> Reply:
  match out halt:
    case None{} _:
      Reply{Job.done{Oc.Outcome.unsupported{}}, bs}
    case Some{xs} True{}:
      Reply{Job.done{Oc.Outcome.halt{List.reverse(&2, Bytes(), rs), xs}}, bs}
    case Some{xs} False{}:
      Resume(Job.live{ins, Con{xs, rs}}, at, bs)

def Serve(status: U32, +at: U32, +a: U32, +n: U32, most: U32, ins: Messages(), rs: Messages(), +bs: Mm.Buffers) -> Reply:
  match status:
    case 0:
      Reply{Job.live{ins, rs}, bs}
    case 1:
      Input(at, a, n, ins, rs, bs)
    case 2:
      Output(Read(Has(bs, at, a, n), at, a, n, bs), True{}, at, ins, rs, bs)
    case 3:
      Output(Read(Has(bs, at, a, n), at, a, n, bs), False{}, at, ins, rs, bs)
    case 4:
      Grow(U32.is_lt(a, 3), at, a, n, most, Job.live{ins, rs}, bs)
    case 5:
      Reply{Job.done{Oc.Outcome.out_of_memory{}}, bs}
    case 6:
      Reply{Job.done{Oc.Outcome.no_result{}}, bs}
    case _:
      Reply{Job.done{Oc.Outcome.unsupported{}}, bs}

def Job.serve(j: Job, +at: U32, most: U32, +bs: Mm.Buffers) -> Reply:
  match j:
    case Job.done{o}:
      Reply{Job.done{o}, bs}
    case Job.live{ins, rs}:
      Serve(Sv.Spirv.control(bs, at), at, Sv.Spirv.control(bs, U32.add(at, 3)), Sv.Spirv.control(bs, U32.add(at, 4)), most, ins, rs, bs)

type Batch is Data:
  Batch{jobs: List<&2, Job>, bs: Mm.Buffers, done: Bool}

def Job.done_now(j: Job) -> Bool:
  match j:
    case Job.live{_, _}:
      False{}
    case Job.done{_}:
      True{}

def Reply.add(r: Reply, acc: List<&2, Job>, done: Bool) -> Batch:
  match r:
    case Reply{+k, cs}:
      Batch{Con{k, acc}, cs, Bool.and(done, Job.done_now(k))}

def Batch.serve(js: List<&2, Job>, +at: U32, +pitch: U32, +most: U32, state: Batch) -> Batch:
  match js state:
    case Nil{} Batch{acc, bs, done}:
      Batch{List.reverse(&2, Job, acc), bs, done}
    case Con{j, rest} Batch{acc, bs, done}:
      Batch.serve(rest, U32.add(at, pitch), pitch, most, Reply.add(Job.serve(j, at, most, bs), acc, done))

def Results(js: List<&2, Job>, +other: Oc.Outcome) -> List<&2, Oc.Outcome>:
  match js:
    case Nil{}:
      Nil{}
    case Con{Job.done{o}, rest}:
      Con{o, Results(rest, other)}
    case Con{Job.live{_, _}, rest}:
      Con{other, Results(rest, other)}

type Dispatch is Data:
  Dispatch.ok{batch: Batch, order: List<&2, Nat>}
  Dispatch.failed{jobs: List<&2, Job>}

def Dispatch.after(ran: Ds.Ran, js: List<&2, Job>, pitch: U32, most: U32) -> Dispatch:
  match ran:
    case Ds.Ran{Ds.Run.on{Nil{}, cs}, _, rest}:
      Dispatch.ok{Batch.serve(js, 0, pitch, most, Batch{Nil{}, cs, True{}}), rest}
    case _:
      Dispatch.failed{js}

# One group per lane. The model keeps race histories for the whole dispatch.
def Batch.go(f: Nat, state: Dispatch, +m: Sx.Module, +c: Ln.Code, +count: U32, +pitch: U32, +most: U32, +steps: Nat, +limit: Nat) -> List<&2, Oc.Outcome>:
  match f state:
    case _ Dispatch.failed{js}:
      Results(js, Oc.Outcome.unsupported{})
    case _ Dispatch.ok{Batch{js, _, True{}}, _}:
      Results(js, Oc.Outcome.not_done{})
    case 0n Dispatch.ok{Batch{js, _, False{}}, _}:
      Results(js, Oc.Outcome.not_done{})
    case 1n+p Dispatch.ok{Batch{js, bs, False{}}, order}:
      ran = Ds.Run.go(limit, Ds.Run.new(m, c, Sx.Three{count, 1, 1}, steps, bs), c, order)
      Batch.go(p, Dispatch.after(ran, js, pitch, most), m, c, count, pitch, most, steps, limit)

def Batch.init(inputs: List<&2, Messages()>, +at: U32, +pitch: U32, +turns: U32, bs: Mm.Buffers, js: List<&2, Job>) -> Batch:
  match inputs:
    case Nil{}:
      Batch{List.reverse(&2, Job, js), bs, False{}}
    case Con{xs, rest}:
      cs = Sv.Spirv.with_control(Sv.Spirv.with_control(bs, Pages(at, 0), 1), U32.add(at, 2), turns)
      Batch.init(rest, U32.add(at, pitch), pitch, turns, cs, Con{Job.live{xs, Nil{}}, js})

def Batch.start(part: Maybe<&2, Sv.Spirv.Part>, f: Nat, code: List<&2, U32>, inputs: List<&2, Messages()>, +count: U32, +most: U32, +turns: U32, order: List<&2, Nat>) -> Maybe<&2, List<&2, Oc.Outcome>>:
  match part:
    case None{}:
      None{}
    case Some{Sv.Spirv.Part{+m, c}}:
      +pitch = U32.mul(most, 16384)
      +blank = Sv.Spirv.buffer(U32.mul(count, pitch), Nil{})
      bs = Mm.Buffers.with(Mm.Buffers.with(Mm.Buffers.with(Sv.Spirv.first(code), 0, blank), 1, blank), 2, blank)
      cs = Sv.Spirv.with_control(Sv.Spirv.with_control(bs, Ma.Lane.pitch(), pitch), Ma.Lane.count(), count)
      +steps = Nat.mul(1n+U32.to_nat(turns), Sx.Module.words(m))
      Some{Batch.go(f, Dispatch.ok{Batch.init(inputs, 0, pitch, turns, cs, Nil{}), order}, m, c, count, pitch, most, steps, Nat.mul(U32.to_nat(count), steps))}

def Batch.checked(ok: Bool, f: Nat, code: List<&2, U32>, inputs: List<&2, Messages()>, count: U32, most: U32, turns: U32, order: List<&2, Nat>) -> Maybe<&2, List<&2, Oc.Outcome>>:
  match ok:
    case False{}:
      None{}
    case True{}:
      Batch.start(Sv.Spirv.part(Ma.Machine.lanes.words(1)), f, code, inputs, count, most, turns, order)

# code is the linked instruction buffer from Program.code. Each input list
# starts with its session's input followed by the responses. f limits dispatches,
# turns is the instruction budget per dispatch less one, most is pages per slice.
def Batch.run(f: Nat, +code: List<&2, U32>, +inputs: List<&2, Messages()>, +most: U32, turns: U32, order: List<&2, Nat>) -> Maybe<&2, List<&2, Oc.Outcome>>:
  match inputs:
    case Nil{}:
      Some{Nil{}}
    case Con{_, _}:
      +n = List.length(&2, Messages(), inputs)
      +count = U32.from_nat(n)
      valid = Nat.is_le(n, 65535n) && U32.is_ne(most, 0) && U32.is_le(most, U32.div(65535, count))
      Batch.checked(valid && Sv.Spirv.few.go(code, True{}, 0), f, code, inputs, count, most, turns, order)
