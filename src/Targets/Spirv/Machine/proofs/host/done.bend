import Base
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Shared/proofs/nums.bend as Nu
import ../../../../shared/outcome.bend as Oc
import ../../../Model/impl.bend as Sv
import ../../../Model/shared/memory.bend as Mm
import ../../../Shader/proofs/meaning.bend as Me
import ../../impl.bend as Ma
import ../checks.bend as Ck
import ./model.bend as Md
import ./serve.bend as Sr
import ./turns.bend as Tu

# An end of the machine is never "not done"
# =========================================

def is_done(c: Md.Cfg) -> Bool:
  match c:
    case Md.Cfg.end{Oc.Outcome.not_done{}}:
      False{}
    case _:
      True{}

def Done(c: Md.Cfg) -> Data:
  {is_done(c) == True{} : Bool}

def on(s: Maybe<&2, Me.St>, +b: Nat, +r: Md.Rest) -> Done(Md.On(s, b, r)):
  match s:
    case Some{Me.St{_, _}}:
      {==}
    case None{}:
      {==}

def next.if(z: Bool, +s: Maybe<&2, Me.St>, +b: Nat, +r: Md.Rest) -> Done(Bool.pick(Md.Cfg, z, Md.On(s, b, r), Md.Cfg.bad{})):
  match z:
    case True{}:
      on(s, b, r)
    case False{}:
      {==}

def next(+m: Mm.Buffers, r: Md.Rest) -> Done(Md.Next(m, r)):
  match r:
    case Md.Rest{+ts, +gs, +xs, +qs}:
      next.if(U32.is_eq(Sv.Spirv.control(m, 1), 0), Md.Load(Md.Ready(m, Sv.Spirv.turn(ts))), 1n+Sv.Spirv.turn(ts), Md.Rest{Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs})

def next.maybe(m: Maybe<&2, Mm.Buffers>, +r: Md.Rest) -> Done(Md.Next.if(m, r)):
  match m:
    case Some{+d}:
      next(d, r)
    case None{}:
      {==}

def input.if(ok: Bool, +m: Mm.Buffers, +a: U32, +n: U32, +x: List<&2, Word(8n)>, +xs: Md.Bytes(), +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +qs: Md.Bytes()) -> Done(Md.Input.if(ok, m, a, n, x, xs, ts, gs, qs)):
  match ok:
    case True{}:
      next.maybe(Sv.Spirv.put(m, a, n, x), Md.Rest{ts, gs, Bool.pick(Md.Bytes(), Sv.Spirv.is_short(x, n), Con{x, xs}, xs), qs})
    case False{}:
      {==}

def input(+m: Mm.Buffers, +a: U32, +n: U32, r: Md.Rest) -> Done(Md.Input(m, a, n, r)):
  match r:
    case Md.Rest{_, _, Nil{}, _}:
      {==}
    case Md.Rest{+ts, +gs, Con{+x, +xs}, +qs}:
      input.if(Sv.Spirv.input.fits(List.length(&2, Word(8n), x)), m, a, n, x, xs, ts, gs, qs)

def halt(q: Maybe<&2, List<&2, Word(8n)>>, r: Md.Rest) -> Done(Md.Halt(q, r)):
  match q r:
    case Some{_} Md.Rest{_, _, _, _}:
      {==}
    case None{} _:
      {==}

def ask(q: Maybe<&2, List<&2, Word(8n)>>, +m: Mm.Buffers, r: Md.Rest) -> Done(Md.Ask(q, m, r)):
  match q r:
    case Some{+x} Md.Rest{+ts, +gs, +xs, +qs}:
      next(m, Md.Rest{ts, gs, xs, Con{x, qs}})
    case None{} _:
      {==}

def pages(+m: Mm.Buffers, +a: U32, +n: U32, r: Md.Rest, +most: U32) -> Done(Md.Pages(m, a, n, r, most)):
  match r:
    case Md.Rest{+ts, +gs, +xs, +qs}:
      next.maybe(Sv.Spirv.grow(m, a, n, Sv.Spirv.answer(gs), most), Md.Rest{ts, Sv.Spirv.rest(Maybe<&2, Nat>, gs), xs, qs})

def low(b0: Bool, b1: Bool, b2: Bool, +m: Mm.Buffers, +a: U32, +n: U32, +r: Md.Rest, +most: U32) -> Done(Md.Serve(U32{WCon{b0, WCon{b1, WCon{b2, Word.zero(Nu.n29())}}}}, m, a, n, r, most)):
  match b0 b1 b2:
    case False{} False{} False{}:
      next(m, r)
    case True{} False{} False{}:
      input(m, a, n, r)
    case False{} True{} False{}:
      halt(Sv.Spirv.said(m, a, n), r)
    case True{} True{} False{}:
      ask(Sv.Spirv.said(m, a, n), m, r)
    case False{} False{} True{}:
      pages(m, a, n, r, most)
    case True{} False{} True{}:
      {==}
    case False{} True{} True{}:
      {==}
    case True{} True{} True{}:
      {==}

def by(z: Bool, +b0: Bool, +b1: Bool, +b2: Bool, +w: Word(Nu.n29()), +m: Mm.Buffers, +a: U32, +n: U32, +r: Md.Rest, +most: U32, e: {Sr.Zero(Nu.n29(), w) == z : Bool}) -> Done(Md.Serve(U32{WCon{b0, WCon{b1, WCon{b2, w}}}}, m, a, n, r, most)):
  match z:
    case True{}:
      %Equal.sym(Word(Nu.n29()), w, Word.zero(Nu.n29()), Sr.zero.is(Nu.n29(), w, e)) : Done(Md.Serve(U32{WCon{b0, WCon{b1, WCon{b2, _}}}}, m, a, n, r, most))
      low(b0, b1, b2, m, a, n, r, most)
    case False{}:
      %Equal.sym(Md.Cfg, Md.Serve(U32{WCon{b0, WCon{b1, WCon{b2, w}}}}, m, a, n, r, most), Md.Cfg.bad{}, Sr.high(b0, b1, b2, w, m, a, n, r, most, e)) : Done(_)
      {==}

def serve(s: U32, +m: Mm.Buffers, +a: U32, +n: U32, +r: Md.Rest, +most: U32) -> Done(Md.Serve(s, m, a, n, r, most)):
  match s:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, +w}}}}:
      by(Sr.Zero(Nu.n29(), w), b0, b1, b2, w, m, a, n, r, most, {==})

def over(s: Maybe<&2, Me.St>, +r: Md.Rest, +most: U32) -> Done(Md.Over(s, r, most)):
  match s:
    case Some{Me.St{_, +m}}:
      serve(Sv.Spirv.control(m, 0), m, Sv.Spirv.control(m, 3), Sv.Spirv.control(m, 4), r, most)
    case None{}:
      {==}

def turn(b: Nat, +vs: List<&2, U32>, +m: Mm.Buffers, +r: Md.Rest) -> Done(Md.Turn(b, vs, m, r)):
  match b:
    case 0n:
      {==}
    case 1n++p:
      on(Me.Code.run(Ma.Turn(), 0, 0, 0, vs, m), p, r)

def word(z: Bool, +w: Word(Nu.n32()), +vs: List<&2, U32>, +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, e: {Sr.Zero(Nu.n32(), w) == z : Bool}) -> Done(Md.Step.on(Some{U32{w}}, vs, m, b, r, most)):
  match z:
    case True{}:
      %Equal.sym(Word(Nu.n32()), w, Word.zero(Nu.n32()), Sr.zero.is(Nu.n32(), w, e)) : Done(Md.Step.on(Some{U32{_}}, vs, m, b, r, most))
      over(Me.Code.run(Ck.Z(Ma.Machine.shader()), 0, 0, 0, vs, m), r, most)
    case False{}:
      %Equal.sym(Md.Cfg, Md.Step.on(Some{U32{w}}, vs, m, b, r, most), Md.Turn(b, vs, m, r), Tu.another(w, vs, m, b, r, most, e)) : Done(_)
      turn(b, vs, m, r)

def step.on(y: Maybe<&2, U32>, +vs: List<&2, U32>, +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32) -> Done(Md.Step.on(y, vs, m, b, r, most)):
  match y:
    case Some{U32{+w}}:
      word(Sr.Zero(Nu.n32(), w), w, vs, m, b, r, most, {==})
    case None{}:
      {==}

def step(c: Md.Cfg, +most: U32, h: Done(c)) -> Done(Md.Step(c, most)):
  match c h:
    case Md.Cfg.on{+vs, +m, +b, +r} _:
      step.on(Me.At(U32, vs, 0, 0), vs, m, b, r, most)
    case Md.Cfg.end{+o} g:
      g
    case Md.Cfg.bad{} _:
      {==}

# LAW
def steps(k: Nat, +c: Md.Cfg, +most: U32, h: Done(c)) -> Done(Md.Steps(k, c, most)):
  match k:
    case 0n:
      h
    case 1n+p:
      steps(p, Md.Step(c, most), most, step(c, most, h))
