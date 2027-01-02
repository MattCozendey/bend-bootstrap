import Base
import ../../../../../Spirv/impl.bend as Sv
import ../../../../../Spirv/shared/memory.bend as Mm
import ../../../Shader/proofs/meaning.bend as Me
import ../../../Shader/proofs/shader.bend as S
import ../../impl.bend as Ma
import ../checks.bend as Ck
import ../../../Link/proofs/terms.bend as Te

# The machine under its host, one turn at a time
# ==============================================
#
# A step is a turn of the machine, or what comes between two dispatches: the machine keeps its variables,
# the host serves the status, and the machine starts again. The driver's choice of lanes has no part in
# it, and neither has the number of steps that a lane takes: ./law.bend says that the host's run
# (Spirv/impl.bend) does the same.

def Bytes() -> Data:
  List<&2, List<&2, Word(8n)>>

# what the driver and the host still have: the turns of the next dispatches, the answers to requests for
# pages, the input and the responses, and the requests so far, the last first
type Rest is Data:
  Rest{turns: List<&2, Nat>, grows: List<&2, Maybe<&2, Nat>>, ins: Bytes(), reqs: Bytes()}

# in a dispatch, with the variables vs, the buffers m and at most b turns more; at the end; or where the
# specs define nothing
type Cfg is Data:
  Cfg.on{vs: List<&2, U32>, m: Mm.Buffers, b: Nat, r: Rest}
  Cfg.end{o: Sv.Spirv.Outcome}
  Cfg.bad{}

def end.of2() -> Cfg:
  Cfg.end{Te.out_of_memory.of2()}


def end.no_result() -> Cfg:
  Cfg.end{Sv.Spirv.Outcome.no_result{}}


# The start of a dispatch
# -----------------------

def On(s: Maybe<&2, Me.St>, b: Nat, r: Rest) -> Cfg:
  match s:
    case Some{Me.St{vs, m}}:
      Cfg.on{vs, m, b, r}
    case None{}:
      Cfg.bad{}

# the buffers as the host leaves them for a dispatch of 1 + t turns
def Ready(m: Mm.Buffers, t: Nat) -> Mm.Buffers:
  Sv.Spirv.with_control(Te.with_control.of2(m), 2, U32.from_nat(t))

def Load(m: Mm.Buffers) -> Maybe<&2, Me.St>:
  Me.Code.run(Ck.A(Ma.Machine.shader()), 0, 0, 0, S.Zeros(28n), m)

# the next dispatch
def Next(+m: Mm.Buffers, r: Rest) -> Cfg:
  match r:
    case Rest{+ts, gs, xs, qs}:
      +t = Sv.Spirv.turn(ts)
      Bool.pick(Cfg, U32.is_eq(Sv.Spirv.control(m, 1), 0), On(Load(Ready(m, t)), 1n+t, Rest{Sv.Spirv.rest(Nat, ts), gs, xs, qs}), Cfg.bad{})

def Next.if(m: Maybe<&2, Mm.Buffers>, r: Rest) -> Cfg:
  match m:
    case Some{+d}:
      Next(d, r)
    case None{}:
      Cfg.bad{}

# What the host does
# ------------------

def Input.if(ok: Bool, +m: Mm.Buffers, +a: U32, +n: U32, +x: List<&2, Word(8n)>, +xs: Bytes(), ts: List<&2, Nat>, gs: List<&2, Maybe<&2, Nat>>, qs: Bytes()) -> Cfg:
  match ok:
    case True{}:
      Next.if(Sv.Spirv.put(m, a, n, x), Rest{ts, gs, Bool.pick(Bytes(), Sv.Spirv.is_short(x, n), Con{x, xs}, xs), qs})
    case False{}:
      end.of2()

# the input or the next response, for n bytes at a
def Input(+m: Mm.Buffers, +a: U32, +n: U32, r: Rest) -> Cfg:
  match r:
    case Rest{_, _, Nil{}, qs}:
      Cfg.end{Sv.Spirv.Outcome.yield{List.reverse(&2, List<&2, Word(8n)>, qs)}}
    case Rest{ts, gs, Con{+x, +xs}, qs}:
      Input.if(Te.fits.of4(x), m, a, n, x, xs, ts, gs, qs)

def Halt(out: Maybe<&2, List<&2, Word(8n)>>, r: Rest) -> Cfg:
  match out r:
    case Some{x} Rest{_, _, _, qs}:
      Cfg.end{Sv.Spirv.Outcome.halt{List.reverse(&2, List<&2, Word(8n)>, qs), x}}
    case None{} _:
      Cfg.bad{}

def Ask(q: Maybe<&2, List<&2, Word(8n)>>, +m: Mm.Buffers, r: Rest) -> Cfg:
  match q r:
    case Some{x} Rest{ts, gs, xs, qs}:
      Next(m, Rest{ts, gs, xs, Con{x, qs}})
    case None{} _:
      Cfg.bad{}

def Pages(m: Mm.Buffers, a: U32, n: U32, r: Rest, most: U32) -> Cfg:
  match r:
    case Rest{ts, +gs, xs, qs}:
      Next.if(Sv.Spirv.grow(m, a, n, Sv.Spirv.answer(gs), most), Rest{ts, Te.rest.of2(gs), xs, qs})

def Serve(s: U32, +m: Mm.Buffers, +a: U32, +n: U32, r: Rest, most: U32) -> Cfg:
  match s:
    case 0:
      Next(m, r)
    case 1:
      Input(m, a, n, r)
    case 2:
      Halt(Sv.Spirv.said(m, a, n), r)
    case 3:
      Ask(Sv.Spirv.said(m, a, n), m, r)
    case 4:
      Pages(m, a, n, r, most)
    case 5:
      end.of2()
    case 6:
      end.no_result()
    case _:
      Cfg.bad{}

# Steps
# -----

# the end of a dispatch: the machine keeps its variables, and the host serves
def Over(s: Maybe<&2, Me.St>, r: Rest, most: U32) -> Cfg:
  match s:
    case Some{Me.St{_, +m}}:
      Serve(Sv.Spirv.control(m, 0), m, Sv.Spirv.control(m, 3), Sv.Spirv.control(m, 4), r, most)
    case None{}:
      Cfg.bad{}

def Turn(b: Nat, vs: List<&2, U32>, m: Mm.Buffers, r: Rest) -> Cfg:
  match b:
    case 0n:
      Cfg.bad{}
    case 1n+p:
      On(Me.Code.run(Ma.Turn(), 0, 0, 0, vs, m), p, r)

# run: whether the machine takes another turn in this dispatch
def Step.on(run: Maybe<&2, U32>, vs: List<&2, U32>, m: Mm.Buffers, b: Nat, r: Rest, most: U32) -> Cfg:
  match run:
    case Some{0}:
      Over(Me.Code.run(Ck.Z(Ma.Machine.shader()), 0, 0, 0, vs, m), r, most)
    case Some{_}:
      Turn(b, vs, m, r)
    case None{}:
      Cfg.bad{}

def Step(c: Cfg, most: U32) -> Cfg:
  match c:
    case Cfg.on{+vs, m, b, r}:
      Step.on(Me.At(U32, vs, 0, 0), vs, m, b, r, most)
    case c0:
      c0

def Steps(k: Nat, c: Cfg, +most: U32) -> Cfg:
  match k:
    case 0n:
      c
    case 1n+p:
      Steps(p, Step(c, most), most)

def Steps.of2(k12: Nat, k3: Nat, c: Cfg, most: U32) -> Cfg:
  Steps(Nat.add(k12, k3), c, most)


def Step.Steps(k1: Nat, c: Cfg, +most: U32) -> Cfg:
  Step(Steps(k1, c, most), most)


def Steps.Steps(k2: Nat, k1: Nat, c: Cfg, +most: U32) -> Cfg:
  Steps(k2, Steps(k1, c, most), most)

def Steps.of3(k2: Nat, k1: Nat, c: Cfg, most: U32) -> Cfg:
  Steps.Steps(k2, k1, c, most)

def Steps.Steps2(k4: Nat, k3: Nat, k2: Nat, c1: Cfg, +most: U32) -> Cfg:
  Steps(k4, Steps.Steps(k3, k2, c1, most), most)

def Steps.Steps22(k1: Nat, k4: Nat, k3: Nat, k2: Nat, c1: Cfg, +most: U32) -> Cfg:
  Steps(k1, Steps.Steps2(k4, k3, k2, c1, most), most)


# the start of a run of the code, for the input i and the responses rs
def Start(code: List<&2, U32>, turns: List<&2, Nat>, grows: List<&2, Maybe<&2, Nat>>, ins: Bytes()) -> Cfg:
  Next(Sv.Spirv.first(code), Rest{turns, grows, ins, Nil{}})
