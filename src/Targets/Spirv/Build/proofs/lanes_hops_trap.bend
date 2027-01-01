import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../shared/outcome.bend as Oc
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/proofs/host/act.bend as Ac
import ../../Machine/proofs/host/live.bend as Lv
import ../../Machine/proofs/host/mark.bend as Mk
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/serve.bend as Sr
import ../../Machine/proofs/host/sure.bend as Su
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/tail.bend as T
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_follow.bend as F
import ./lanes_follow_end.bend as Fe
import ./lanes_follow_same.bend as Fs
import ./lanes_follow_serves.bend as Se
import ./lanes_state.bend as S

# The end without a result
# ========================

# For Ways.hops.law of ./lanes_hops.bend: a run of the model ends without a result only where the machine asks for 6. LEMMA fell

def is_other(c: Md.Cfg) -> Bool:
  match c:
    case Md.Cfg.end{Oc.Outcome.no_result{}}:
      False{}
    case _:
      True{}

def Ok(c: Md.Cfg) -> Data:
  {is_other(c) == True{} : Bool}

def on(s: Maybe<&2, Me.St>, +b: Nat, +r: Md.Rest) -> Ok(Md.On(s, b, r)):
  match s:
    case Some{Me.St{_, _}}:
      {==}
    case None{}:
      {==}

def next.if(z: Bool, +s: Maybe<&2, Me.St>, +b: Nat, +r: Md.Rest) -> Ok(Bool.pick(Md.Cfg, z, Md.On(s, b, r), Md.Cfg.bad{})):
  match z:
    case True{}:
      on(s, b, r)
    case False{}:
      {==}

def next(+m: Mm.Buffers, r: Md.Rest) -> Ok(Md.Next(m, r)):
  match r:
    case Md.Rest{+ts, +gs, +xs, +qs}:
      next.if(U32.is_eq(Sv.Spirv.control(m, 1), 0), Md.Load(Md.Ready(m, Sv.Spirv.turn(ts))), 1n+Sv.Spirv.turn(ts), Md.Rest{Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs})

def next.maybe(m: Maybe<&2, Mm.Buffers>, +r: Md.Rest) -> Ok(Md.Next.if(m, r)):
  match m:
    case Some{+d}:
      next(d, r)
    case None{}:
      {==}

def input.if(ok: Bool, +m: Mm.Buffers, +a: U32, +n: U32, +x: List<&2, Word(8n)>, +xs: Md.Bytes(), +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +qs: Md.Bytes()) -> Ok(Md.Input.if(ok, m, a, n, x, xs, ts, gs, qs)):
  match ok:
    case True{}:
      next.maybe(Sv.Spirv.put(m, a, n, x), Md.Rest{ts, gs, Bool.pick(Md.Bytes(), Sv.Spirv.is_short(x, n), Con{x, xs}, xs), qs})
    case False{}:
      {==}

def input(+m: Mm.Buffers, +a: U32, +n: U32, r: Md.Rest) -> Ok(Md.Input(m, a, n, r)):
  match r:
    case Md.Rest{_, _, Nil{}, _}:
      {==}
    case Md.Rest{+ts, +gs, Con{+x, +xs}, +qs}:
      input.if(Sv.Spirv.input.fits(List.length(&2, Word(8n), x)), m, a, n, x, xs, ts, gs, qs)

def halt(q: Maybe<&2, List<&2, Word(8n)>>, r: Md.Rest) -> Ok(Md.Halt(q, r)):
  match q r:
    case Some{_} Md.Rest{_, _, _, _}:
      {==}
    case None{} _:
      {==}

def ask(q: Maybe<&2, List<&2, Word(8n)>>, +m: Mm.Buffers, r: Md.Rest) -> Ok(Md.Ask(q, m, r)):
  match q r:
    case Some{+x} Md.Rest{+ts, +gs, +xs, +qs}:
      next(m, Md.Rest{ts, gs, xs, Con{x, qs}})
    case None{} _:
      {==}

def pages(+m: Mm.Buffers, +a: U32, +n: U32, r: Md.Rest, +most: U32) -> Ok(Md.Pages(m, a, n, r, most)):
  match r:
    case Md.Rest{+ts, +gs, +xs, +qs}:
      next.maybe(Md.Granted(m, a, n, Sv.Spirv.answer(gs), most), Md.Rest{ts, Sv.Spirv.rest(Maybe<&2, Nat>, gs), xs, qs})

def late(c: Md.Cfg, h: Ok(c)) -> Ok(Su.Late(c)):
  match c h:
    case Md.Cfg.on{_, _, _, _} _:
      {==}
    case Md.Cfg.end{_} h0:
      h0
    case Md.Cfg.bad{} _:
      {==}

def idle(g: Bool, +c: Md.Cfg, h: Ok(c)) -> Ok(Su.Idle(g, c)):
  match g:
    case True{}:
      late(c, h)
    case False{}:
      h

def stale(g: Bool, +a: U32, c: Md.Cfg, h: Ok(c)) -> Ok(Su.Stale(g, a, c)):
  match g c h:
    case True{} Md.Cfg.on{_, _, _, _} _:
      {==}
    case True{} Md.Cfg.end{_} h0:
      h0
    case True{} Md.Cfg.bad{} _:
      {==}
    case False{} _ h0:
      h0

def Fell(+s: U32, +m: Mm.Buffers, +a: U32, +n: U32, +r: Md.Rest, +most: U32) -> Data:
  Gc.Alt({s == 6 : U32}, Ok(Se.Step(s, m, a, n, r, most)))

def low(b0: Bool, b1: Bool, b2: Bool, +m: Mm.Buffers, +a: U32, +n: U32, +r: Md.Rest, +most: U32) -> Fell(Se.Bits(b0, b1, b2, Word.zero(Nu.n29())), m, a, n, r, most):
  match b0 b1 b2:
    case False{} False{} False{}:
      Inr{idle(Md.Shared(most), Md.Next(m, r), next(m, r))}
    case True{} False{} False{}:
      Inr{input(m, a, n, r)}
    case False{} True{} False{}:
      Inr{halt(Sv.Spirv.said(m, a, n), r)}
    case True{} True{} False{}:
      Inr{ask(Sv.Spirv.said(m, a, n), m, r)}
    case False{} False{} True{}:
      Inr{stale(Md.Gives(most), a, Md.Pages(m, a, n, r, most), pages(m, a, n, r, most))}
    case True{} False{} True{}:
      Inr{{==}}
    case False{} True{} True{}:
      Inl{{==}}
    case True{} True{} True{}:
      Inr{{==}}

def high(+b0: Bool, +b1: Bool, +b2: Bool, +w: Word(Nu.n29()), +m: Mm.Buffers, +a: U32, +n: U32, +r: Md.Rest, +most: U32, +e: {Sr.Zero(Nu.n29(), w) == False{} : Bool}) -> Ok(Se.Step(Se.Bits(b0, b1, b2, w), m, a, n, r, most)):
  %Equal.sym(Md.Cfg, Md.Serve(Se.Bits(b0, b1, b2, w), m, a, n, r, most), Md.Cfg.bad{}, Sr.high(b0, b1, b2, w, m, a, n, r, most, e)) : Ok(Su.After(Se.Bits(b0, b1, b2, w), a, _, most))
  %Equal.sym(Md.Cfg, Su.After(Se.Bits(b0, b1, b2, w), a, Md.Cfg.bad{}, most), Md.Cfg.bad{}, Se.after.high(b0, b1, b2, w, a, most, e)) : Ok(_)
  {==}

def by(z: Bool, +b0: Bool, +b1: Bool, +b2: Bool, +w: Word(Nu.n29()), +m: Mm.Buffers, +a: U32, +n: U32, +r: Md.Rest, +most: U32, +e: {Sr.Zero(Nu.n29(), w) == z : Bool}) -> Fell(Se.Bits(b0, b1, b2, w), m, a, n, r, most):
  match z:
    case True{}:
      %Equal.sym(Word(Nu.n29()), w, Word.zero(Nu.n29()), Sr.zero.is(Nu.n29(), w, e)) : Fell(Se.Bits(b0, b1, b2, _), m, a, n, r, most)
      low(b0, b1, b2, m, a, n, r, most)
    case False{}:
      Inr{high(b0, b1, b2, w, m, a, n, r, most, e)}

def serve(s: U32, +m: Mm.Buffers, +a: U32, +n: U32, +r: Md.Rest, +most: U32) -> Fell(s, m, a, n, r, most):
  match s:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, +w}}}}:
      by(Sr.Zero(Nu.n29(), w), b0, b1, b2, w, m, a, n, r, most, {==})

def none(+s: U32, +y: Md.Cfg, +e: {y == Md.Cfg.end{Oc.Outcome.no_result{}} : Md.Cfg}, h: Gc.Alt({s == 6 : U32}, Ok(y))) -> {s == 6 : U32}:
  match h:
    case Inl{e6}:
      e6
    case Inr{o}:
      K.ff({s == 6 : U32}, (%e : Ok(_); o))

def served(+two: Nat, +most: U32, +left: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +o: Lv.Other, +m: Mm.Buffers, +r: Md.Rest, +st: U32, +a: U32, +k: U32, +ms: S.Control.is(m, 0, st),
  +h: {Mk.Step(Fe.Cfg(two, left, pc, fp, alt, sp, acc, o, m, r), most) == Md.Cfg.end{Oc.Outcome.no_result{}} : Md.Cfg}, sv: Ac.Served(Fe.Cfg(two, left, pc, fp, alt, sp, acc, o, m, r), m, pc, fp, alt, sp, acc, r, most, st, a, k)) -> S.Control.is(m, 0, 6):
  (+m5, h1) = sv
  (+e, _) = h1
  +c = {Fe.Cfg(two, left, pc, fp, alt, sp, acc, o, m, r) : Md.Cfg}
  +y = {Se.Step(st, m5, a, k, r, most) : Md.Cfg}
  %none(st, y, Equal.trans(Md.Cfg, y, Mk.Step(c, most), Md.Cfg.end{Oc.Outcome.no_result{}}, Equal.sym(Md.Cfg, Mk.Step(c, most), y, Equal.trans(Md.Cfg, Mk.Step(c, most), Su.Step(c, most), y, Fs.plain(c, most, Fe.no.mark(two, left, pc, fp, alt, sp, acc, o, m, r)), e)), h), serve(st, m5, a, k, r, most)) : S.Control.is(m, 0, _)
  ms

def read(+two: Nat, +most: U32, +left: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +o: Lv.Other, +m: Mm.Buffers, +r: Md.Rest, +bg: Lo.Big(m), +h: {Mk.Step(Fe.Cfg(two, left, pc, fp, alt, sp, acc, o, m, r), most) == Md.Cfg.end{Oc.Outcome.no_result{}} : Md.Cfg},
  x0: Sigma<&2, &2, U32, x => S.Control.is(m, 0, x)>, x3: Sigma<&2, &2, U32, x => S.Control.is(m, 3, x)>, x4: Sigma<&2, &2, U32, x => S.Control.is(m, 4, x)>) -> S.Control.is(m, 0, 6):
  (+st, +ms) = x0
  (+a, r3) = x3
  (+k, r4) = x4
  +c = {Fe.Cfg(two, left, pc, fp, alt, sp, acc, o, m, r) : Md.Cfg}
  served(two, most, left, pc, fp, alt, sp, acc, o, m, r, st, a, k, ms, h, Ac.over(c, m, left, pc, fp, alt, sp, Gr.U(two), acc, 0n, r, most, st, a, k, bg, (o, {==}), ms, r3, r4))

# LEMMA
def fell(+two: Nat, +most: U32, +left: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +o: Lv.Other, +m: Mm.Buffers, +r: Md.Rest, +bg: Lo.Big(m), +h: {Mk.Step(Fe.Cfg(two, left, pc, fp, alt, sp, acc, o, m, r), most) == Md.Cfg.end{Oc.Outcome.no_result{}} : Md.Cfg}) -> S.Control.is(m, 0, 6):
  read(two, most, left, pc, fp, alt, sp, acc, o, m, r, bg, h, Fe.has(m, 0, bg, {==}), Fe.has(m, 3, bg, {==}), Fe.has(m, 4, bg, {==}))
