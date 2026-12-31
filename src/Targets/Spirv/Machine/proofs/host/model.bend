import Base
import ../../../../shared/outcome.bend as Oc
import ../../../Model/impl.bend as Sv
import ../../../Model/shared/memory.bend as Mm
import ../../../Shader/proofs/meaning.bend as Me
import ../../../Shader/proofs/shader.bend as S
import ../../impl.bend as Ma
import ../checks.bend as Ck

# The machine under its host, one turn at a time
# ==============================================
#
# A step is a turn of the machine, or what comes between two dispatches: the machine keeps its variables,
# the host serves the status, and the machine starts again. The driver's choice of lanes has no part in
# it, and neither has the number of steps that a lane takes: ./law.bend says that the host's run
# (Targets/Spirv/Model/impl.bend) does the same.

def Bytes() -> Data:
  List<&2, List<&2, Word(8n)>>

# what the driver and the host still have: the widths and budgets of the next dispatches, the answers to requests for
# pages, the input and the responses, and the requests so far, the last first
type Rest is Data:
  Rest{rounds: List<&2, Sv.Spirv.Round>, grows: List<&2, Maybe<&2, Nat>>, ins: Bytes(), reqs: Bytes()}

# the input and the responses that the host still has
def Rest.ins(r: Rest) -> Bytes():
  match r:
    case Rest{_, _, xs, _}:
      xs

# the requests so far, the last first
def Rest.reqs(r: Rest) -> Bytes():
  match r:
    case Rest{_, _, _, qs}:
      qs

# in a dispatch, with the variables vs, the buffers m and at most b turns more; at the end; or where the
# specs define nothing
type Cfg is Data:
  Cfg.on{vs: List<&2, U32>, m: Mm.Buffers, b: Nat, r: Rest}
  Cfg.end{o: Oc.Outcome}
  Cfg.bad{}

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
  Sv.Spirv.with_control(Sv.Spirv.with_control(m, 0, 0), 2, U32.from_nat(t))

def Load(m: Mm.Buffers) -> Maybe<&2, Me.St>:
  Me.Code.run(Ck.A(Ma.Machine.shader()), 0, 0, 0, S.Zeros(28n), m)

# the next dispatch
def Next(+m: Mm.Buffers, r: Rest) -> Cfg:
  match r:
    case Rest{+ts, gs, xs, qs}:
      +t = Sv.Spirv.turn(ts)
      Bool.pick(Cfg, U32.is_eq(Sv.Spirv.control(m, 1), 0), On(Load(Ready(m, t)), 1n+t, Rest{Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs}), Cfg.bad{})

def Next.if(m: Maybe<&2, Mm.Buffers>, r: Rest) -> Cfg:
  match m:
    case Some{+d}:
      Next(d, r)
    case None{}:
      Cfg.bad{}

# What the host does
# ------------------

def Input.if(ok: Bool, +m: Mm.Buffers, +a: U32, +n: U32, +x: List<&2, Word(8n)>, +xs: Bytes(), ts: List<&2, Sv.Spirv.Round>, gs: List<&2, Maybe<&2, Nat>>, qs: Bytes()) -> Cfg:
  match ok:
    case True{}:
      Next.if(Sv.Spirv.put(m, a, n, x), Rest{ts, gs, Bool.pick(Bytes(), Sv.Spirv.is_short(x, n), Con{x, xs}, xs), qs})
    case False{}:
      Cfg.end{Oc.Outcome.out_of_memory{}}

# the input or the next response, for n bytes at a
def Input(+m: Mm.Buffers, +a: U32, +n: U32, r: Rest) -> Cfg:
  match r:
    case Rest{_, _, Nil{}, qs}:
      Cfg.end{Oc.Outcome.yield{List.reverse(&2, List<&2, Word(8n)>, qs)}}
    case Rest{ts, gs, Con{+x, +xs}, qs}:
      Input.if(Sv.Spirv.input.fits(List.length(&2, Word(8n), x)), m, a, n, x, xs, ts, gs, qs)

def Halt(out: Maybe<&2, List<&2, Word(8n)>>, r: Rest) -> Cfg:
  match out r:
    case Some{x} Rest{_, _, _, qs}:
      Cfg.end{Oc.Outcome.halt{List.reverse(&2, List<&2, Word(8n)>, qs), x}}
    case None{} _:
      Cfg.bad{}

def Ask(q: Maybe<&2, List<&2, Word(8n)>>, +m: Mm.Buffers, r: Rest) -> Cfg:
  match q r:
    case Some{x} Rest{ts, gs, xs, qs}:
      Next(m, Rest{ts, gs, xs, Con{x, qs}})
    case None{} _:
      Cfg.bad{}

# whether there is a host that may give pages. `most` is the most pages that it gives, and a buffer has fewer than 65536. The lanes besides the first one have none: with 65536 or more,
# the answer to each request for pages is 0, as Asked of ../../group.bend gives it, and no buffer grows
def Has.host(most: U32) -> Bool:
  U32.is_lt(most, 65536)

# the most pages of a state of Native: those of the host, or what `most` has past 65536. A lane has a piece of the memory, and Native gives it no more pages than that piece has
def Max(+most: U32) -> Nat:
  Bool.pick(Nat, Has.host(most), U32.to_nat(most), U32.to_nat(U32.sub(most, 65536)))

def max.host(+most: U32, h: {Has.host(most) == True{} : Bool}) -> {U32.to_nat(most) == Max(most) : Nat}:
  %Equal.sym(Bool, Has.host(most), True{}, h) : {U32.to_nat(most) == Bool.pick(Nat, _, U32.to_nat(most), U32.to_nat(U32.sub(most, 65536))) : Nat}
  {==}

def Granted.if(b: Bool, +m: Mm.Buffers, a: U32, n: U32, x: Maybe<&2, Nat>, most: U32) -> Maybe<&2, Mm.Buffers>:
  match b:
    case True{}:
      Sv.Spirv.grow(m, a, n, x, most)
    case False{}:
      Some{Sv.Spirv.with_control(m, 4, 0)}

def Granted(+m: Mm.Buffers, +a: U32, +n: U32, +x: Maybe<&2, Nat>, +most: U32) -> Maybe<&2, Mm.Buffers>:
  Granted.if(Has.host(most), m, a, n, x, most)

def granted.host(+m: Mm.Buffers, +a: U32, +n: U32, +x: Maybe<&2, Nat>, +most: U32, +h: {Has.host(most) == True{} : Bool}) -> {Granted(m, a, n, x, most) == Sv.Spirv.grow(m, a, n, x, most) : Maybe<&2, Mm.Buffers>}:
  %Equal.sym(Bool, Has.host(most), True{}, h) : {Granted.if(_, m, a, n, x, most) == Sv.Spirv.grow(m, a, n, x, most) : Maybe<&2, Mm.Buffers>}
  {==}

def granted.none(+m: Mm.Buffers, +a: U32, +n: U32, +x: Maybe<&2, Nat>, +most: U32, +h: {Has.host(most) == False{} : Bool}) -> {Granted(m, a, n, x, most) == Some{Sv.Spirv.with_control(m, 4, 0)} : Maybe<&2, Mm.Buffers>}:
  %Equal.sym(Bool, Has.host(most), False{}, h) : {Granted.if(_, m, a, n, x, most) == Some{Sv.Spirv.with_control(m, 4, 0)} : Maybe<&2, Mm.Buffers>}
  {==}

def Pages(m: Mm.Buffers, a: U32, n: U32, r: Rest, most: U32) -> Cfg:
  match r:
    case Rest{ts, +gs, xs, qs}:
      Next.if(Granted(m, a, n, Sv.Spirv.answer(gs), most), Rest{ts, Sv.Spirv.rest(Maybe<&2, Nat>, gs), xs, qs})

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
      Cfg.end{Oc.Outcome.out_of_memory{}}
    case 6:
      Cfg.end{Oc.Outcome.no_result{}}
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

# the start of a run of the code, for the input i and the responses rs
def Start(code: List<&2, U32>, rounds: List<&2, Sv.Spirv.Round>, grows: List<&2, Maybe<&2, Nat>>, ins: Bytes()) -> Cfg:
  Next(Sv.Spirv.first(code), Rest{rounds, grows, ins, Nil{}})
