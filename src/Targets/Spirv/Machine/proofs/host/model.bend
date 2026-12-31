import Base
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Shared/proofs/u32.bend as U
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

# WHICH HOST THERE IS. `most` is the most pages that it gives, and a buffer has fewer than 65536: a plain host. Two other numbers have a meaning only here, for a lane among others:
# - Unasked(): the host of the first lane. It may give pages that the program did not ask for (./sure.bend), and no more than 65535 in all.
# - 65536 and what is left: there is no host. The lanes besides the first one have none: the answer to each request for pages is 0, as Asked of ../../group.bend gives it, and no buffer grows.
def Unasked() -> U32:
  131072

def Plain(most: U32) -> Bool:
  U32.is_lt(most, 65536)

def Gives(most: U32) -> Bool:
  U32.is_eq(most, Unasked())

# a host of a run with many lanes: other words may stand in the place of the answer after a dispatch that asked nothing, for the first lane and for each other one
def Shared(most: U32) -> Bool:
  Bool.not(Plain(most))

# whether there is a host that may give pages
def Has.host(+most: U32) -> Bool:
  Plain(most) || Gives(most)

# the most pages that it gives
def Cap(+most: U32) -> U32:
  Bool.pick(U32, Gives(most), 65535, most)

# the most pages of a state of Native: those of the host, or what `most` has past 65536. A lane has a piece of the memory, and Native gives it no more pages than that piece has
def Max(+most: U32) -> Nat:
  Bool.pick(Nat, Has.host(most), U32.to_nat(Cap(most)), U32.to_nat(U32.sub(most, 65536)))

# what the link says of the answers of the host (OpenAllTrue of ../../../Link/proofs/contracts.bend): whether there is a host; or nothing, when it may give pages unasked. The program computes how many pages it needs, some come
# unasked, and then it asks for more than there is room for, although the pages that it needs in all would have room
def Says.if(g: Bool, h: Bool) -> Maybe<&2, Bool>:
  match g:
    case True{}:
      None{}
    case False{}:
      Some{h}

def Says(+most: U32) -> Maybe<&2, Bool>:
  Says.if(Gives(most), Has.host(most))

def max.host(+most: U32, h: {Has.host(most) == True{} : Bool}) -> {U32.to_nat(Cap(most)) == Max(most) : Nat}:
  %Equal.sym(Bool, Has.host(most), True{}, h) : {U32.to_nat(Cap(most)) == Bool.pick(Nat, _, U32.to_nat(Cap(most)), U32.to_nat(U32.sub(most, 65536))) : Nat}
  {==}

def plain.host(+most: U32, h: {Plain(most) == True{} : Bool}) -> {Has.host(most) == True{} : Bool}:
  %Equal.sym(Bool, Plain(most), True{}, h) : {(_ || Gives(most)) == True{} : Bool}
  {==}

# a plain host gives only what the program asks for
def plain.asked(b: Bool, +most: U32, +e: {Gives(most) == b : Bool}, +h: {Plain(most) == True{} : Bool}) -> {Gives(most) == False{} : Bool}:
  match b:
    case False{}:
      e
    case True{}:
      K.ft({Gives(most) == False{} : Bool}, Equal.sym(Bool, False{}, True{}, (%U.u32.eq(most, Unasked(), e) : {Plain(_) == True{} : Bool}; h)))

def plain.not(+most: U32, h: {Plain(most) == True{} : Bool}) -> {Gives(most) == False{} : Bool}:
  plain.asked(Gives(most), most, {==}, h)

def shared.not(+most: U32, h: {Plain(most) == True{} : Bool}) -> {Shared(most) == False{} : Bool}:
  %Equal.sym(Bool, Plain(most), True{}, h) : {Bool.not(_) == False{} : Bool}
  {==}

def gives.if(b: Bool, +most: U32, +e: {Plain(most) == b : Bool}, h: {Bool.not(b) == False{} : Bool}) -> {Gives(most) == False{} : Bool}:
  match b e:
    case True{} e0:
      plain.not(most, e0)
    case False{} _:
      K.ft({Gives(most) == False{} : Bool}, h)

def gives.not(+most: U32, h: {Shared(most) == False{} : Bool}) -> {Gives(most) == False{} : Bool}:
  gives.if(Plain(most), most, {==}, h)

# whatever a program does with a plain host, nothing is given unasked
def plain.quiet(a: Bool, +most: U32, h: {Plain(most) == True{} : Bool}) -> {(a && Gives(most)) == False{} : Bool}:
  match a:
    case True{}:
      plain.not(most, h)
    case False{}:
      {==}

def plain.cap(+most: U32, h: {Plain(most) == True{} : Bool}) -> {Cap(most) == most : U32}:
  %Equal.sym(Bool, Gives(most), False{}, plain.asked(Gives(most), most, {==}, h)) : {Bool.pick(U32, _, 65535, most) == most : U32}
  {==}

def max.plain(+most: U32, +h: {Plain(most) == True{} : Bool}) -> {U32.to_nat(most) == Max(most) : Nat}:
  %plain.cap(most, h) : {U32.to_nat(_) == Max(most) : Nat}
  max.host(most, plain.host(most, h))

# a lane without a host gets nothing unasked
def none.gives(a: Bool, b: Bool, h: {(a || b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case True{}:
      K.ft({b == False{} : Bool}, h)
    case False{}:
      h

def none.quiet(a: Bool, +most: U32, h: {Has.host(most) == False{} : Bool}) -> {(a && Gives(most)) == False{} : Bool}:
  match a:
    case True{}:
      none.gives(Plain(most), Gives(most), h)
    case False{}:
      {==}

def plain.says(+most: U32, +h: {Plain(most) == True{} : Bool}) -> {Says(most) == Some{True{}} : Maybe<&2, Bool>}:
  %Equal.sym(Bool, Gives(most), False{}, plain.not(most, h)) : {Says.if(_, Has.host(most)) == Some{True{}} : Maybe<&2, Bool>}
  %Equal.sym(Bool, Has.host(most), True{}, plain.host(most, h)) : {Some{_} == Some{True{}} : Maybe<&2, Bool>}
  {==}

def Granted.if(b: Bool, +m: Mm.Buffers, a: U32, n: U32, x: Maybe<&2, Nat>, cap: U32) -> Maybe<&2, Mm.Buffers>:
  match b:
    case True{}:
      Sv.Spirv.grow(m, a, n, x, cap)
    case False{}:
      Some{Sv.Spirv.with_control(m, 4, 0)}

def Granted(+m: Mm.Buffers, +a: U32, +n: U32, +x: Maybe<&2, Nat>, +most: U32) -> Maybe<&2, Mm.Buffers>:
  Granted.if(Has.host(most), m, a, n, x, Cap(most))

def granted.cap(+m: Mm.Buffers, +a: U32, +n: U32, +x: Maybe<&2, Nat>, +most: U32, +h: {Has.host(most) == True{} : Bool}) -> {Granted(m, a, n, x, most) == Sv.Spirv.grow(m, a, n, x, Cap(most)) : Maybe<&2, Mm.Buffers>}:
  %Equal.sym(Bool, Has.host(most), True{}, h) : {Granted.if(_, m, a, n, x, Cap(most)) == Sv.Spirv.grow(m, a, n, x, Cap(most)) : Maybe<&2, Mm.Buffers>}
  {==}

def granted.host(+m: Mm.Buffers, +a: U32, +n: U32, +x: Maybe<&2, Nat>, +most: U32, +h: {Plain(most) == True{} : Bool}) -> {Granted(m, a, n, x, most) == Sv.Spirv.grow(m, a, n, x, most) : Maybe<&2, Mm.Buffers>}:
  %plain.cap(most, h) : {Granted(m, a, n, x, most) == Sv.Spirv.grow(m, a, n, x, _) : Maybe<&2, Mm.Buffers>}
  granted.cap(m, a, n, x, most, plain.host(most, h))

def granted.none(+m: Mm.Buffers, +a: U32, +n: U32, +x: Maybe<&2, Nat>, +most: U32, +h: {Has.host(most) == False{} : Bool}) -> {Granted(m, a, n, x, most) == Some{Sv.Spirv.with_control(m, 4, 0)} : Maybe<&2, Mm.Buffers>}:
  %Equal.sym(Bool, Has.host(most), False{}, h) : {Granted.if(_, m, a, n, x, Cap(most)) == Some{Sv.Spirv.with_control(m, 4, 0)} : Maybe<&2, Mm.Buffers>}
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
