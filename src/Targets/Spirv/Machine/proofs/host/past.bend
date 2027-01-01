# What steps of the model leave to the host
# =========================================
#
# LEMMA steps.past: the requests only grow, and the inputs only get fewer.
# LEMMA steps.same: a run without an input that makes no request is the same with any inputs and any requests before it.

import Base
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Shared/proofs/nums.bend as Nu
import ../../../Model/impl.bend as Sv
import ../../../Model/shared/memory.bend as Mm
import ../../../Shader/proofs/meaning.bend as Me
import ../../../Shader/proofs/shader.bend as S
import ../../impl.bend as Ma
import ../checks.bend as Ck
import ./model.bend as M
import ./serve.bend as Sr
import ./turns.bend as Tu

def Bs() -> Data:
  List<&2, Word(8n)>

# Fewer inputs, more requests
# ---------------------------

def Past(+r: M.Rest, +q: M.Rest) -> Data:
  K.P2(Sigma<&2, &2, M.Bytes(), pre => {M.Rest.reqs(q) == List.append(&2, Bs(), pre, M.Rest.reqs(r)) : M.Bytes()}>, Sigma<&2, &2, M.Bytes(), gone => {M.Rest.ins(r) == List.append(&2, Bs(), gone, M.Rest.ins(q)) : M.Bytes()}>)

def past.refl(+ts: List<&2, Sv.Spirv.Round>, +us: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +hs: Sr.Grows(), +xs: M.Bytes(), +qs: M.Bytes()) -> Past(M.Rest{ts, gs, xs, qs}, M.Rest{us, hs, xs, qs}):
  ((Nil{}, {==}), (Nil{}, {==}))

def app.trans(+a: M.Bytes(), +b: M.Bytes(), +c: M.Bytes(), +p: M.Bytes(), +q: M.Bytes(), e: {b == List.append(&2, Bs(), p, a) : M.Bytes()}, f: {c == List.append(&2, Bs(), q, b) : M.Bytes()}) -> {c == List.append(&2, Bs(), List.append(&2, Bs(), q, p), a) : M.Bytes()}:
  %Equal.sym(M.Bytes(), List.append(&2, Bs(), List.append(&2, Bs(), q, p), a), List.append(&2, Bs(), q, List.append(&2, Bs(), p, a)), K.app.assoc(Bs(), q, p, a)) : {c == _ : M.Bytes()}
  %e : {c == List.append(&2, Bs(), q, _) : M.Bytes()}
  f

def past.trans(+a: M.Rest, +b: M.Rest, +c: M.Rest, h: Past(a, b), g: Past(b, c)) -> Past(a, c):
  ((+p, e), (+x, i)) = h
  ((+q, f), (+y, j)) = g
  ((List.append(&2, Bs(), q, p), app.trans(M.Rest.reqs(a), M.Rest.reqs(b), M.Rest.reqs(c), p, q, e, f)),
    (List.append(&2, Bs(), x, y), app.trans(M.Rest.ins(c), M.Rest.ins(b), M.Rest.ins(a), y, x, j, i)))

def Grown(+r: M.Rest, c: M.Cfg) -> Data:
  match c:
    case M.Cfg.on{_, _, _, +q}:
      Past(r, q)
    case _:
      Unit

def on.past(y: Maybe<&2, Me.St>, +b: Nat, +r: M.Rest, +q: M.Rest, h: Past(r, q)) -> Grown(r, M.On(y, b, q)):
  match y:
    case Some{Me.St{_, _}}:
      h
    case None{}:
      Unit{}

def next.pick(z: Bool, +y: Maybe<&2, Me.St>, +b: Nat, +r: M.Rest, +q: M.Rest, h: Past(r, q)) -> Grown(r, Bool.pick(M.Cfg, z, M.On(y, b, q), M.Cfg.bad{})):
  match z:
    case True{}:
      on.past(y, b, r, q, h)
    case False{}:
      Unit{}

def next.past(+m: Mm.Buffers, +r: M.Rest, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +xs: M.Bytes(), +qs: M.Bytes(), h: Past(r, M.Rest{Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs})) -> Grown(r, M.Next(m, M.Rest{ts, gs, xs, qs})):
  next.pick(U32.is_eq(Sv.Spirv.control(m, 1), 0), M.Load(M.Ready(m, Sv.Spirv.turn(ts))), 1n+Sv.Spirv.turn(ts), r, M.Rest{Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs}, h)

def next.if.past(m: Maybe<&2, Mm.Buffers>, +r: M.Rest, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +xs: M.Bytes(), +qs: M.Bytes(), h: Past(r, M.Rest{Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs})) -> Grown(r, M.Next.if(m, M.Rest{ts, gs, xs, qs})):
  match m:
    case Some{+d}:
      next.past(d, r, ts, gs, xs, qs, h)
    case None{}:
      Unit{}

def short(b: Bool, +x: Bs(), +xs: M.Bytes()) -> Sigma<&2, &2, M.Bytes(), gone => {Con{x, xs} == List.append(&2, Bs(), gone, Bool.pick(M.Bytes(), b, Con{x, xs}, xs)) : M.Bytes()}>:
  match b:
    case True{}:
      (Nil{}, {==})
    case False{}:
      ([x], {==})

def input.past(ok: Bool, +m: Mm.Buffers, +a: U32, +n: U32, +x: Bs(), +xs: M.Bytes(), +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +qs: M.Bytes()) ->
  Grown(M.Rest{ts, gs, Con{x, xs}, qs}, M.Input.if(ok, m, a, n, x, xs, ts, gs, qs)):
  match ok:
    case True{}:
      next.if.past(Sv.Spirv.put(m, a, n, x), M.Rest{ts, gs, Con{x, xs}, qs}, ts, gs, Bool.pick(M.Bytes(), Sv.Spirv.is_short(x, n), Con{x, xs}, xs), qs, ((Nil{}, {==}), short(Sv.Spirv.is_short(x, n), x, xs)))
    case False{}:
      Unit{}

def inputs.past(+m: Mm.Buffers, +a: U32, +n: U32, xs: M.Bytes(), +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +qs: M.Bytes()) -> Grown(M.Rest{ts, gs, xs, qs}, M.Input(m, a, n, M.Rest{ts, gs, xs, qs})):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      input.past(Sv.Spirv.input.fits(List.length(&2, Word(8n), x)), m, a, n, x, rest, ts, gs, qs)

def halt.past(out: Maybe<&2, Bs()>, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +xs: M.Bytes(), +qs: M.Bytes()) -> Grown(M.Rest{ts, gs, xs, qs}, M.Halt(out, M.Rest{ts, gs, xs, qs})):
  match out:
    case Some{_}:
      Unit{}
    case None{}:
      Unit{}

def ask.past(q: Maybe<&2, Bs()>, +m: Mm.Buffers, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +xs: M.Bytes(), +qs: M.Bytes()) -> Grown(M.Rest{ts, gs, xs, qs}, M.Ask(q, m, M.Rest{ts, gs, xs, qs})):
  match q:
    case Some{+x}:
      next.past(m, M.Rest{ts, gs, xs, qs}, ts, gs, xs, Con{x, qs}, (([x], {==}), (Nil{}, {==})))
    case None{}:
      Unit{}

def low.past(b0: Bool, b1: Bool, b2: Bool, +m: Mm.Buffers, +a: U32, +n: U32, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +xs: M.Bytes(), +qs: M.Bytes(), +most: U32) ->
  Grown(M.Rest{ts, gs, xs, qs}, M.Serve(U32{WCon{b0, WCon{b1, WCon{b2, Word.zero(Nu.n29())}}}}, m, a, n, M.Rest{ts, gs, xs, qs}, most)):
  match b0 b1 b2:
    case False{} False{} False{}:
      next.past(m, M.Rest{ts, gs, xs, qs}, ts, gs, xs, qs, past.refl(ts, Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, gs, xs, qs))
    case True{} False{} False{}:
      inputs.past(m, a, n, xs, ts, gs, qs)
    case False{} True{} False{}:
      halt.past(Sv.Spirv.said(m, a, n), ts, gs, xs, qs)
    case True{} True{} False{}:
      ask.past(Sv.Spirv.said(m, a, n), m, ts, gs, xs, qs)
    case False{} False{} True{}:
      next.if.past(Sv.Spirv.grow(m, a, n, Sv.Spirv.answer(gs), most), M.Rest{ts, gs, xs, qs}, ts, Sv.Spirv.rest(Maybe<&2, Nat>, gs), xs, qs, past.refl(ts, Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, Sv.Spirv.rest(Maybe<&2, Nat>, gs), xs, qs))
    case True{} False{} True{}:
      Unit{}
    case False{} True{} True{}:
      Unit{}
    case True{} True{} True{}:
      Unit{}

def by.past(z: Bool, +b0: Bool, +b1: Bool, +b2: Bool, +w: Word(Nu.n29()), +m: Mm.Buffers, +a: U32, +n: U32, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +xs: M.Bytes(), +qs: M.Bytes(), +most: U32, e: {Sr.Zero(Nu.n29(), w) == z : Bool}) ->
  Grown(M.Rest{ts, gs, xs, qs}, M.Serve(U32{WCon{b0, WCon{b1, WCon{b2, w}}}}, m, a, n, M.Rest{ts, gs, xs, qs}, most)):
  match z:
    case True{}:
      %Equal.sym(Word(Nu.n29()), w, Word.zero(Nu.n29()), Sr.zero.is(Nu.n29(), w, e)) : Grown(M.Rest{ts, gs, xs, qs}, M.Serve(U32{WCon{b0, WCon{b1, WCon{b2, _}}}}, m, a, n, M.Rest{ts, gs, xs, qs}, most))
      low.past(b0, b1, b2, m, a, n, ts, gs, xs, qs, most)
    case False{}:
      %Equal.sym(M.Cfg, M.Serve(U32{WCon{b0, WCon{b1, WCon{b2, w}}}}, m, a, n, M.Rest{ts, gs, xs, qs}, most), M.Cfg.bad{}, Sr.high(b0, b1, b2, w, m, a, n, M.Rest{ts, gs, xs, qs}, most, e)) : Grown(M.Rest{ts, gs, xs, qs}, _)
      Unit{}

def serve.past(s: U32, +m: Mm.Buffers, +a: U32, +n: U32, r: M.Rest, +most: U32) -> Grown(r, M.Serve(s, m, a, n, r, most)):
  match s r:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, +w}}}} M.Rest{+ts, +gs, +xs, +qs}:
      by.past(Sr.Zero(Nu.n29(), w), b0, b1, b2, w, m, a, n, ts, gs, xs, qs, most, {==})

def over.past(s: Maybe<&2, Me.St>, +r: M.Rest, +most: U32) -> Grown(r, M.Over(s, r, most)):
  match s:
    case Some{Me.St{_, +m}}:
      serve.past(Sv.Spirv.control(m, 0), m, Sv.Spirv.control(m, 3), Sv.Spirv.control(m, 4), r, most)
    case None{}:
      Unit{}

def self(+r: M.Rest) -> Past(r, r):
  ((Nil{}, {==}), (Nil{}, {==}))

def turn.past(b: Nat, +vs: List<&2, U32>, +m: Mm.Buffers, +r: M.Rest) -> Grown(r, M.Turn(b, vs, m, r)):
  match b:
    case 0n:
      Unit{}
    case 1n++p:
      on.past(Me.Code.run(Ma.Turn(), 0, 0, 0, vs, m), p, r, r, self(r))

def word.past(z: Bool, +w: Word(Nu.n32()), +vs: List<&2, U32>, +m: Mm.Buffers, +b: Nat, +r: M.Rest, +most: U32, e: {Sr.Zero(Nu.n32(), w) == z : Bool}) -> Grown(r, M.Step.on(Some{U32{w}}, vs, m, b, r, most)):
  match z:
    case True{}:
      %Equal.sym(Word(Nu.n32()), w, Word.zero(Nu.n32()), Sr.zero.is(Nu.n32(), w, e)) : Grown(r, M.Step.on(Some{U32{_}}, vs, m, b, r, most))
      over.past(Me.Code.run(Ck.Z(Ma.Machine.shader()), 0, 0, 0, vs, m), r, most)
    case False{}:
      %Equal.sym(M.Cfg, M.Step.on(Some{U32{w}}, vs, m, b, r, most), M.Turn(b, vs, m, r), Tu.another(w, vs, m, b, r, most, e)) : Grown(r, _)
      turn.past(b, vs, m, r)

def on.step.past(y: Maybe<&2, U32>, +vs: List<&2, U32>, +m: Mm.Buffers, +b: Nat, +r: M.Rest, +most: U32) -> Grown(r, M.Step.on(y, vs, m, b, r, most)):
  match y:
    case Some{U32{+w}}:
      word.past(Sr.Zero(Nu.n32(), w), w, vs, m, b, r, most, {==})
    case None{}:
      Unit{}

def grown.trans(+r: M.Rest, +q: M.Rest, c: M.Cfg, h: Past(r, q), g: Grown(q, c)) -> Grown(r, c):
  match c g:
    case M.Cfg.on{_, _, _, +p} g0:
      past.trans(r, q, p, h, g0)
    case M.Cfg.end{_} _:
      Unit{}
    case M.Cfg.bad{} _:
      Unit{}

def step.past(+r: M.Rest, c: M.Cfg, +most: U32, h: Grown(r, c)) -> Grown(r, M.Step(c, most)):
  match c h:
    case M.Cfg.on{+vs, +m, +b, +q} h0:
      grown.trans(r, q, M.Step.on(Me.At(U32, vs, 0, 0), vs, m, b, q, most), h0, on.step.past(Me.At(U32, vs, 0, 0), vs, m, b, q, most))
    case M.Cfg.end{_} _:
      Unit{}
    case M.Cfg.bad{} _:
      Unit{}

# LEMMA
def steps.past(k: Nat, +r: M.Rest, +c: M.Cfg, +most: U32, h: Grown(r, c)) -> Grown(r, M.Steps(k, c, most)):
  match k:
    case 0n:
      h
    case 1n+p:
      steps.past(p, r, M.Step(c, most), most, step.past(r, c, most, h))

# Other inputs and requests
# -------------------------

def Shift(xs: M.Bytes(), qs: M.Bytes(), c: M.Cfg) -> M.Cfg:
  match c:
    case M.Cfg.on{vs, m, b, M.Rest{ts, gs, _, _}}:
      M.Cfg.on{vs, m, b, M.Rest{ts, gs, xs, qs}}
    case c0:
      c0

# from the requests qs on: c made one more, or d is c but for xs and ps
def Same(+qs: M.Bytes(), +xs: M.Bytes(), +ps: M.Bytes(), c: M.Cfg, +d: M.Cfg) -> Data:
  match c:
    case M.Cfg.on{+vs, +m, +b, M.Rest{+ts, +gs, +ys, +os}}:
      Either<&2, &2, Sigma<&2, &2, Bs(), q => {os == Con{q, qs} : M.Bytes()}>,
        K.P2({ys == Nil{} : M.Bytes()}, K.P2({os == qs : M.Bytes()}, {d == M.Cfg.on{vs, m, b, M.Rest{ts, gs, xs, ps}} : M.Cfg}))>
    case _:
      Unit

def on.same(y: Maybe<&2, Me.St>, +b: Nat, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +qs: M.Bytes(), +xs: M.Bytes(), +ps: M.Bytes()) -> Same(qs, xs, ps, M.On(y, b, M.Rest{ts, gs, Nil{}, qs}), M.On(y, b, M.Rest{ts, gs, xs, ps})):
  match y:
    case Some{Me.St{_, _}}:
      Inr{({==}, ({==}, {==}))}
    case None{}:
      Unit{}

def next.same.if(z: Bool, +y: Maybe<&2, Me.St>, +b: Nat, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +qs: M.Bytes(), +xs: M.Bytes(), +ps: M.Bytes()) ->
  Same(qs, xs, ps, Bool.pick(M.Cfg, z, M.On(y, b, M.Rest{ts, gs, Nil{}, qs}), M.Cfg.bad{}), Bool.pick(M.Cfg, z, M.On(y, b, M.Rest{ts, gs, xs, ps}), M.Cfg.bad{})):
  match z:
    case True{}:
      on.same(y, b, ts, gs, qs, xs, ps)
    case False{}:
      Unit{}

def next.same(+m: Mm.Buffers, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +qs: M.Bytes(), +xs: M.Bytes(), +ps: M.Bytes()) -> Same(qs, xs, ps, M.Next(m, M.Rest{ts, gs, Nil{}, qs}), M.Next(m, M.Rest{ts, gs, xs, ps})):
  next.same.if(U32.is_eq(Sv.Spirv.control(m, 1), 0), M.Load(M.Ready(m, Sv.Spirv.turn(ts))), 1n+Sv.Spirv.turn(ts), Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, qs, xs, ps)

def grow.same(m: Maybe<&2, Mm.Buffers>, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +qs: M.Bytes(), +xs: M.Bytes(), +ps: M.Bytes()) -> Same(qs, xs, ps, M.Next.if(m, M.Rest{ts, gs, Nil{}, qs}), M.Next.if(m, M.Rest{ts, gs, xs, ps})):
  match m:
    case Some{+d}:
      next.same(d, ts, gs, qs, xs, ps)
    case None{}:
      Unit{}

def halt.same(out: Maybe<&2, Bs()>, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +qs: M.Bytes(), +xs: M.Bytes(), +ps: M.Bytes(), +d: M.Cfg) -> Same(qs, xs, ps, M.Halt(out, M.Rest{ts, gs, Nil{}, qs}), d):
  match out:
    case Some{_}:
      Unit{}
    case None{}:
      Unit{}

def asked.on(y: Maybe<&2, Me.St>, +b: Nat, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +q: Bs(), +qs: M.Bytes(), +xs: M.Bytes(), +ps: M.Bytes(), +d: M.Cfg) -> Same(qs, xs, ps, M.On(y, b, M.Rest{ts, gs, Nil{}, Con{q, qs}}), d):
  match y:
    case Some{Me.St{_, _}}:
      Inl{(q, {==})}
    case None{}:
      Unit{}

def asked.if(z: Bool, +y: Maybe<&2, Me.St>, +b: Nat, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +q: Bs(), +qs: M.Bytes(), +xs: M.Bytes(), +ps: M.Bytes(), +d: M.Cfg) -> Same(qs, xs, ps, Bool.pick(M.Cfg, z, M.On(y, b, M.Rest{ts, gs, Nil{}, Con{q, qs}}), M.Cfg.bad{}), d):
  match z:
    case True{}:
      asked.on(y, b, ts, gs, q, qs, xs, ps, d)
    case False{}:
      Unit{}

def ask.same(q: Maybe<&2, Bs()>, +m: Mm.Buffers, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +qs: M.Bytes(), +xs: M.Bytes(), +ps: M.Bytes(), +d: M.Cfg) -> Same(qs, xs, ps, M.Ask(q, m, M.Rest{ts, gs, Nil{}, qs}), d):
  match q:
    case Some{+x}:
      asked.if(U32.is_eq(Sv.Spirv.control(m, 1), 0), M.Load(M.Ready(m, Sv.Spirv.turn(ts))), 1n+Sv.Spirv.turn(ts), Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, x, qs, xs, ps, d)
    case None{}:
      Unit{}

def low.same(b0: Bool, b1: Bool, b2: Bool, +m: Mm.Buffers, +a: U32, +n: U32, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +qs: M.Bytes(), +xs: M.Bytes(), +ps: M.Bytes(), +most: U32) ->
  Same(qs, xs, ps, M.Serve(U32{WCon{b0, WCon{b1, WCon{b2, Word.zero(Nu.n29())}}}}, m, a, n, M.Rest{ts, gs, Nil{}, qs}, most), M.Serve(U32{WCon{b0, WCon{b1, WCon{b2, Word.zero(Nu.n29())}}}}, m, a, n, M.Rest{ts, gs, xs, ps}, most)):
  match b0 b1 b2:
    case False{} False{} False{}:
      next.same(m, ts, gs, qs, xs, ps)
    case True{} False{} False{}:
      Unit{}
    case False{} True{} False{}:
      halt.same(Sv.Spirv.said(m, a, n), ts, gs, qs, xs, ps, M.Serve(2, m, a, n, M.Rest{ts, gs, xs, ps}, most))
    case True{} True{} False{}:
      ask.same(Sv.Spirv.said(m, a, n), m, ts, gs, qs, xs, ps, M.Serve(3, m, a, n, M.Rest{ts, gs, xs, ps}, most))
    case False{} False{} True{}:
      grow.same(Sv.Spirv.grow(m, a, n, Sv.Spirv.answer(gs), most), ts, Sv.Spirv.rest(Maybe<&2, Nat>, gs), qs, xs, ps)
    case True{} False{} True{}:
      Unit{}
    case False{} True{} True{}:
      Unit{}
    case True{} True{} True{}:
      Unit{}

def by.same(z: Bool, +b0: Bool, +b1: Bool, +b2: Bool, +w: Word(Nu.n29()), +m: Mm.Buffers, +a: U32, +n: U32, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +qs: M.Bytes(), +xs: M.Bytes(), +ps: M.Bytes(), +most: U32, e: {Sr.Zero(Nu.n29(), w) == z : Bool}) ->
  Same(qs, xs, ps, M.Serve(U32{WCon{b0, WCon{b1, WCon{b2, w}}}}, m, a, n, M.Rest{ts, gs, Nil{}, qs}, most), M.Serve(U32{WCon{b0, WCon{b1, WCon{b2, w}}}}, m, a, n, M.Rest{ts, gs, xs, ps}, most)):
  match z:
    case True{}:
      %Equal.sym(Word(Nu.n29()), w, Word.zero(Nu.n29()), Sr.zero.is(Nu.n29(), w, e)) :
        Same(qs, xs, ps, M.Serve(U32{WCon{b0, WCon{b1, WCon{b2, _}}}}, m, a, n, M.Rest{ts, gs, Nil{}, qs}, most), M.Serve(U32{WCon{b0, WCon{b1, WCon{b2, _}}}}, m, a, n, M.Rest{ts, gs, xs, ps}, most))
      low.same(b0, b1, b2, m, a, n, ts, gs, qs, xs, ps, most)
    case False{}:
      %Equal.sym(M.Cfg, M.Serve(U32{WCon{b0, WCon{b1, WCon{b2, w}}}}, m, a, n, M.Rest{ts, gs, Nil{}, qs}, most), M.Cfg.bad{}, Sr.high(b0, b1, b2, w, m, a, n, M.Rest{ts, gs, Nil{}, qs}, most, e)) :
        Same(qs, xs, ps, _, M.Serve(U32{WCon{b0, WCon{b1, WCon{b2, w}}}}, m, a, n, M.Rest{ts, gs, xs, ps}, most))
      Unit{}

def serve.same(s: U32, +m: Mm.Buffers, +a: U32, +n: U32, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +qs: M.Bytes(), +xs: M.Bytes(), +ps: M.Bytes(), +most: U32) ->
  Same(qs, xs, ps, M.Serve(s, m, a, n, M.Rest{ts, gs, Nil{}, qs}, most), M.Serve(s, m, a, n, M.Rest{ts, gs, xs, ps}, most)):
  match s:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, +w}}}}:
      by.same(Sr.Zero(Nu.n29(), w), b0, b1, b2, w, m, a, n, ts, gs, qs, xs, ps, most, {==})

def over.same(s: Maybe<&2, Me.St>, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +qs: M.Bytes(), +xs: M.Bytes(), +ps: M.Bytes(), +most: U32) ->
  Same(qs, xs, ps, M.Over(s, M.Rest{ts, gs, Nil{}, qs}, most), M.Over(s, M.Rest{ts, gs, xs, ps}, most)):
  match s:
    case Some{Me.St{_, +m}}:
      serve.same(Sv.Spirv.control(m, 0), m, Sv.Spirv.control(m, 3), Sv.Spirv.control(m, 4), ts, gs, qs, xs, ps, most)
    case None{}:
      Unit{}

def turn.same(b: Nat, +vs: List<&2, U32>, +m: Mm.Buffers, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +qs: M.Bytes(), +xs: M.Bytes(), +ps: M.Bytes()) ->
  Same(qs, xs, ps, M.Turn(b, vs, m, M.Rest{ts, gs, Nil{}, qs}), M.Turn(b, vs, m, M.Rest{ts, gs, xs, ps})):
  match b:
    case 0n:
      Unit{}
    case 1n++p:
      on.same(Me.Code.run(Ma.Turn(), 0, 0, 0, vs, m), p, ts, gs, qs, xs, ps)

def word.same(z: Bool, +w: Word(Nu.n32()), +vs: List<&2, U32>, +m: Mm.Buffers, +b: Nat, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +qs: M.Bytes(), +xs: M.Bytes(), +ps: M.Bytes(), +most: U32, +e: {Sr.Zero(Nu.n32(), w) == z : Bool}) ->
  Same(qs, xs, ps, M.Step.on(Some{U32{w}}, vs, m, b, M.Rest{ts, gs, Nil{}, qs}, most), M.Step.on(Some{U32{w}}, vs, m, b, M.Rest{ts, gs, xs, ps}, most)):
  match z:
    case True{}:
      %Equal.sym(Word(Nu.n32()), w, Word.zero(Nu.n32()), Sr.zero.is(Nu.n32(), w, e)) :
        Same(qs, xs, ps, M.Step.on(Some{U32{_}}, vs, m, b, M.Rest{ts, gs, Nil{}, qs}, most), M.Step.on(Some{U32{_}}, vs, m, b, M.Rest{ts, gs, xs, ps}, most))
      over.same(Me.Code.run(Ck.Z(Ma.Machine.shader()), 0, 0, 0, vs, m), ts, gs, qs, xs, ps, most)
    case False{}:
      %Equal.sym(M.Cfg, M.Step.on(Some{U32{w}}, vs, m, b, M.Rest{ts, gs, Nil{}, qs}, most), M.Turn(b, vs, m, M.Rest{ts, gs, Nil{}, qs}), Tu.another(w, vs, m, b, M.Rest{ts, gs, Nil{}, qs}, most, e)) :
        Same(qs, xs, ps, _, M.Step.on(Some{U32{w}}, vs, m, b, M.Rest{ts, gs, xs, ps}, most))
      %Equal.sym(M.Cfg, M.Step.on(Some{U32{w}}, vs, m, b, M.Rest{ts, gs, xs, ps}, most), M.Turn(b, vs, m, M.Rest{ts, gs, xs, ps}), Tu.another(w, vs, m, b, M.Rest{ts, gs, xs, ps}, most, e)) :
        Same(qs, xs, ps, M.Turn(b, vs, m, M.Rest{ts, gs, Nil{}, qs}), _)
      turn.same(b, vs, m, ts, gs, qs, xs, ps)

def step.same(y: Maybe<&2, U32>, +vs: List<&2, U32>, +m: Mm.Buffers, +b: Nat, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +qs: M.Bytes(), +xs: M.Bytes(), +ps: M.Bytes(), +most: U32) ->
  Same(qs, xs, ps, M.Step.on(y, vs, m, b, M.Rest{ts, gs, Nil{}, qs}, most), M.Step.on(y, vs, m, b, M.Rest{ts, gs, xs, ps}, most)):
  match y:
    case Some{U32{+w}}:
      word.same(Sr.Zero(Nu.n32(), w), w, vs, m, b, ts, gs, qs, xs, ps, most, {==})
    case None{}:
      Unit{}

# a list is not a part of itself
def longer(pre: M.Bytes(), +q: Bs(), +qs: M.Bytes()) -> {Nat.is_le(1n+List.length(&2, Bs(), qs), List.length(&2, Bs(), List.append(&2, Bs(), pre, Con{q, qs}))) == True{} : Bool}:
  match pre:
    case Nil{}:
      K.le.refl(1n+List.length(&2, Bs(), qs))
    case Con{_, +rest}:
      K.le.succ(1n+List.length(&2, Bs(), qs), List.length(&2, Bs(), List.append(&2, Bs(), rest, Con{q, qs})), longer(rest, q, qs))

def never(n: Nat) -> {Nat.is_le(1n+n, n) == False{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      never(p)

def not.more(-G: Type, +pre: M.Bytes(), +q: Bs(), +qs: M.Bytes(), e: {qs == List.append(&2, Bs(), pre, Con{q, qs}) : M.Bytes()}) -> G:
  K.ff(G, Equal.trans(Bool, False{}, Nat.is_le(1n+List.length(&2, Bs(), qs), List.length(&2, Bs(), qs)), True{},
    Equal.sym(Bool, Nat.is_le(1n+List.length(&2, Bs(), qs), List.length(&2, Bs(), qs)), False{}, never(List.length(&2, Bs(), qs))),
    (%Equal.sym(M.Bytes(), qs, List.append(&2, Bs(), pre, Con{q, qs}), e) : {Nat.is_le(1n+List.length(&2, Bs(), qs), List.length(&2, Bs(), _)) == True{} : Bool}; longer(pre, q, qs))))

def no.return.of(-G: Type, +r: M.Rest, +q: Bs(), +qs: M.Bytes(), +s: M.Rest, +er: {M.Rest.reqs(r) == Con{q, qs} : M.Bytes()}, +es: {M.Rest.reqs(s) == qs : M.Bytes()}, h: Past(r, s)) -> G:
  ((+pre, +e), _) = h
  not.more(G, pre, q, qs, Equal.trans(M.Bytes(), qs, M.Rest.reqs(s), List.append(&2, Bs(), pre, Con{q, qs}), Equal.sym(M.Bytes(), M.Rest.reqs(s), qs, es),
    (%er : {M.Rest.reqs(s) == List.append(&2, Bs(), pre, _) : M.Bytes()}; e)))

# a run that has made one more request does not come back to qs
def no.return(-G: Type, +k: Nat, +c: M.Cfg, +vs: List<&2, U32>, +m: Mm.Buffers, +b: Nat, +r: M.Rest, +q: Bs(), +qs: M.Bytes(), +ws: List<&2, U32>, +ds: Mm.Buffers, +a: Nat, +s: M.Rest, +most: U32,
  ec: {c == M.Cfg.on{vs, m, b, r} : M.Cfg}, +er: {M.Rest.reqs(r) == Con{q, qs} : M.Bytes()}, e: {M.Steps(k, c, most) == M.Cfg.on{ws, ds, a, s} : M.Cfg}, +es: {M.Rest.reqs(s) == qs : M.Bytes()}) -> G:
  no.return.of(G, r, q, qs, s, er, es, (%e : Grown(r, _); steps.past(k, r, c, most, (%Equal.sym(M.Cfg, c, M.Cfg.on{vs, m, b, r}, ec) : Grown(r, _); self(r)))))
