# The model without a host loses no pages either
# =============================================
#
# As LEMMA step of ./lanes_follow_swells.bend, for a lane without a host: nothing is given, asked or not. For Ways.hops.law of ./lanes_hops.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Link/proofs/boot.bend as Bo
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/impl.bend as Sv
import ../../Model/proofs/pages.bend as Pg
import ../../Model/proofs/up.bend as Up
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/lane.bend as Ln
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/shader.bend as Sr
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/checks.bend as Ck
import ../../Machine/proofs/together_marks.bend as Mz
import ../../Machine/proofs/touched_there.bend as Th
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/serve.bend as Se
import ../../Machine/proofs/host/sure.bend as Su
import ../../Machine/proofs/host/mark.bend as Mk
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_boots_host.bend as H
import ./lanes_boots_kept.bend as Bk
import ./lanes_done_told.bend as Td
import ./lanes_x2_pages.bend as Xp
import ./lanes_like_host.bend as Lh
import ./lanes_follow.bend as F
import ./lanes_follow_serves.bend as Fs
import ./lanes_follow_host.bend as Fh
import ./lanes_follow_swells.bend as Sw
import ./lanes_hops_sees.bend as Hs

def none(+n: U32, +m: Mm.Buffers, +a: U32, +k: U32, +x: Maybe<&2, Nat>, +most: U32, +eh: {Md.Has.host(most) == False{} : Bool}, h: Sw.Fine(n, m)) -> Sw.Each(n, Md.Granted(m, a, k, x, most)):
  %Equal.sym(Maybe<&2, Mm.Buffers>, Md.Granted(m, a, k, x, most), Some{Sv.Spirv.with_control(m, 4, 0)}, Md.granted.none(m, a, k, x, most, eh)) : Sw.Each(n, _)
  Sw.word(n, m, 4, 0, h)

def bare(+us: Sw.Vs(), +m: Mm.Buffers, +r: Md.Rest, +most: U32, +eh: {Md.Has.host(most) == False{} : Bool}) -> {m == Su.Turn.sees(us, m, r, most) : Mm.Buffers}:
  Fh.sees.bare(us, m, r, most, Md.none.gives(Md.Plain(most), Md.Gives(most), eh))

def pages(+n: U32, +m: Mm.Buffers, +a: U32, +k: U32, r: Md.Rest, +most: U32, +eh: {Md.Has.host(most) == False{} : Bool}, +h: Sw.Fine(n, m)) -> Sw.Cf(n, Md.Pages(m, a, k, r, most)):
  match r:
    case Md.Rest{+ts, +gs, +xs, +qs}:
      Sw.next.each(Md.Granted(m, a, k, Sv.Spirv.answer(gs), most), n, Md.Rest{ts, Sv.Spirv.rest(Maybe<&2, Nat>, gs), xs, qs}, none(n, m, a, k, Sv.Spirv.answer(gs), most, eh, h))

def served.low(b0: Bool, b1: Bool, b2: Bool, +n: U32, +m: Mm.Buffers, +a: U32, +k: U32, +r: Md.Rest, +most: U32, +eh: {Md.Has.host(most) == False{} : Bool}, +h: Sw.Fine(n, m)) -> Sw.Cf(n, Sw.Served(Fs.Bits(b0, b1, b2, Word.zero(Nu.n29())), m, a, k, r, most)):
  match b0 b1 b2:
    case False{} False{} False{}:
      Sw.idle(Md.Shared(most), n, Md.Next(m, r), Sw.next(n, m, r, h))
    case True{} False{} False{}:
      Sw.input(n, m, a, k, r, h)
    case False{} True{} False{}:
      Sw.halt(Sv.Spirv.said(m, a, k), n, r)
    case True{} True{} False{}:
      Sw.asked(Sv.Spirv.said(m, a, k), n, m, r, h)
    case False{} False{} True{}:
      Sw.stale(Md.Gives(most), n, a, Md.Pages(m, a, k, r, most), pages(n, m, a, k, r, most, eh, h))
    case True{} False{} True{}:
      Unit{}
    case False{} True{} True{}:
      Unit{}
    case True{} True{} True{}:
      Unit{}

def served.by(z: Bool, +b0: Bool, +b1: Bool, +b2: Bool, +w: Word(Nu.n29()), +n: U32, +m: Mm.Buffers, +a: U32, +k: U32, +r: Md.Rest, +most: U32, +eh: {Md.Has.host(most) == False{} : Bool}, +h: Sw.Fine(n, m), +e: {Se.Zero(Nu.n29(), w) == z : Bool}) -> Sw.Cf(n, Sw.Served(Fs.Bits(b0, b1, b2, w), m, a, k, r, most)):
  match z:
    case True{}:
      %Equal.sym(Word(Nu.n29()), w, Word.zero(Nu.n29()), Se.zero.is(Nu.n29(), w, e)) : Sw.Cf(n, Sw.Served(Fs.Bits(b0, b1, b2, _), m, a, k, r, most))
      served.low(b0, b1, b2, n, m, a, k, r, most, eh, h)
    case False{}:
      %Equal.sym(Md.Cfg, Md.Serve(Fs.Bits(b0, b1, b2, w), m, a, k, r, most), Md.Cfg.bad{}, Se.high(b0, b1, b2, w, m, a, k, r, most, e)) : Sw.Cf(n, Su.After(Fs.Bits(b0, b1, b2, w), a, _, most))
      %Equal.sym(Md.Cfg, Su.After(Fs.Bits(b0, b1, b2, w), a, Md.Cfg.bad{}, most), Md.Cfg.bad{}, Fs.after.high(b0, b1, b2, w, a, most, e)) : Sw.Cf(n, _)
      Unit{}

def served(s: U32, +n: U32, +m: Mm.Buffers, +a: U32, +k: U32, +r: Md.Rest, +most: U32, +eh: {Md.Has.host(most) == False{} : Bool}, +h: Sw.Fine(n, m)) -> Sw.Cf(n, Sw.Served(s, m, a, k, r, most)):
  match s:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, +w}}}}:
      served.by(Se.Zero(Nu.n29(), w), b0, b1, b2, w, n, m, a, k, r, most, eh, h, {==})

def over(s: Maybe<&2, Me.St>, +n: U32, +c: Sh.Code, +us: Sw.Vs(), +m: Mm.Buffers, +r: Md.Rest, +most: U32, +eh: {Md.Has.host(most) == False{} : Bool}, +e: {Me.Code.run(c, 0, 0, 0, us, m) == s : Maybe<&2, Me.St>}, +h: Sw.Fine(n, m)) -> Sw.Cf(n, Su.Over(s, r, most)):
  match s e:
    case Some{Me.St{+ws, +u}} +e1:
      +st = Sv.Spirv.control(u, 0)
      +a = Sv.Spirv.control(u, 3)
      +k = Sv.Spirv.control(u, 4)
      served(st, n, u, a, k, r, most, eh, Sw.at(n, m, u, Sw.ran(c, us, m, ws, u, e1), h))
    case None{} _:
      Unit{}

def turns(q: Bool, +n: U32, +us: Sw.Vs(), +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, +eh: {Md.Has.host(most) == False{} : Bool}, h: Sw.Fine(n, m)) -> Sw.Cf(n, Su.Turns.on(q, us, m, b, r, most)):
  %bare(us, m, r, most, eh) : Sw.Cf(n, Su.Shut(q, Su.Turn.on(us, m, _, b, r, most)))
  Sw.shut(q, n, Su.Turn.on(us, m, m, b, r, most), Sw.may(Su.Turn.fits(us, m, m, most) && Su.Turn.may(us, m, r), n, Md.Turn(b, us, m, r), Sw.turned(b, n, us, m, r, h)))

def sure.by(z: Bool, +w: Word(Nu.n32()), +n: U32, +us: Sw.Vs(), +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, +eh: {Md.Has.host(most) == False{} : Bool}, +h: Sw.Fine(n, m), +e: {Se.Zero(Nu.n32(), w) == z : Bool}) -> Sw.Cf(n, Su.Step.on(Some{U32{w}}, us, m, b, r, most)):
  match z:
    case True{}:
      %Equal.sym(Word(Nu.n32()), w, Word.zero(Nu.n32()), Se.zero.is(Nu.n32(), w, e)) : Sw.Cf(n, Su.Step.on(Some{U32{_}}, us, m, b, r, most))
      over(Me.Code.run(Ck.Z(Ma.Machine.shader()), 0, 0, 0, us, m), n, Ck.Z(Ma.Machine.shader()), us, m, r, most, eh, {==}, h)
    case False{}:
      %Equal.sym(Md.Cfg, Su.Step.on(Some{U32{w}}, us, m, b, r, most), Su.Turns.on(Su.Short(us, most), Su.Full(Su.Short(us, most), us), m, b, r, most), Sw.another(w, us, m, b, r, most, e)) : Sw.Cf(n, _)
      turns(Su.Short(us, most), n, Su.Full(Su.Short(us, most), us), m, b, r, most, eh, h)

def sure(run: Sw.Mu(), +n: U32, +us: Sw.Vs(), +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, +eh: {Md.Has.host(most) == False{} : Bool}, +h: Sw.Fine(n, m)) -> Sw.Cf(n, Su.Step.on(run, us, m, b, r, most)):
  match run:
    case Some{U32{+w}}:
      sure.by(Se.Zero(Nu.n32(), w), w, n, us, m, b, r, most, eh, h, {==})
    case None{}:
      Unit{}

def step.if(q: Bool, +n: U32, +us: Sw.Vs(), +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, +eh: {Md.Has.host(most) == False{} : Bool}, +h: Sw.Fine(n, m)) -> Sw.Cf(n, Bool.pick(Md.Cfg, q, Mk.Mark(Md.Cfg.on{us, m, b, r}), Su.Step(Md.Cfg.on{us, m, b, r}, most))):
  match q:
    case True{}:
      Sw.may(Mk.Calm(Me.Read(m, 0, 0)), n, Mk.Ends(Mk.Turn(us, m), us, b, Mk.Taken(r)), Sw.ends(Mk.Turn(us, m), n, G.Group.turn(), us, List.append(&2, U32, us, Mk.Owns(Mk.Two(us))), m, b, Mk.Taken(r), {==}, h))
    case False{}:
      sure(Me.At(U32, us, 0, 0), n, us, m, b, r, most, eh, h)

def step(+n: U32, +us: Sw.Vs(), +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, +eh: {Md.Has.host(most) == False{} : Bool}, +h: Sw.Fine(n, m)) -> Sw.Cf(n, Mk.Step(Md.Cfg.on{us, m, b, r}, most)):
  step.if(Mk.Cfg.mark(Md.Cfg.on{us, m, b, r}), n, us, m, b, r, most, eh, h)

# Both hosts
# ----------

# the memory of the model has whole pages
def Sound(c: Md.Cfg) -> Data:
  match c:
    case Md.Cfg.on{_, +m, _, _}:
      Hp.Ex(U32, n => Gc.And({W.Size(m, 1) == Some{n} : Sw.Mu()}, Sw.Fine(n, m)))
    case _:
      Unit

def sound.of(c: Md.Cfg, +n: U32, h: Sw.Cf(n, c)) -> Sound(c):
  match c h:
    case Md.Cfg.on{_, +m, _, _} Tuple{+k, Tuple{+e, Tuple{_, +pg}}}:
      (k, (e, (k, (e, (K.le.refl(U32.to_nat(k)), pg)))))
    case Md.Cfg.end{_} _:
      Unit{}
    case Md.Cfg.bad{} _:
      Unit{}

def cap(+most: U32, +eh: {Md.Has.host(most) == True{} : Bool}) -> Sw.Yes(U32.is_lt(Md.Cap(most), 65536)):
  Sw.cap.if(Md.Gives(most), most, {==}, eh)

def step.by(host: Bool, +n: U32, +us: Sw.Vs(), +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, +eh: {Md.Has.host(most) == host : Bool}, +h: Sw.Fine(n, m)) -> Sw.Cf(n, Mk.Step(Md.Cfg.on{us, m, b, r}, most)):
  match host eh:
    case True{} +eh0:
      Sw.step(n, us, m, b, r, most, eh0, cap(most, eh0), h)
    case False{} +eh0:
      step(n, us, m, b, r, most, eh0, h)

# LEMMA
def sound.step(c: Md.Cfg, +most: U32, h: Sound(c)) -> Sound(Mk.Step(c, most)):
  match c h:
    case Md.Cfg.on{+us, +m, +b, +r} Tuple{+n, Tuple{_, +f}}:
      sound.of(Mk.Step(Md.Cfg.on{us, m, b, r}, most), n, step.by(Md.Has.host(most), n, us, m, b, r, most, {==}, f))
    case Md.Cfg.end{_} _:
      Unit{}
    case Md.Cfg.bad{} _:
      Unit{}

def moves.by(host: Bool, +us: Sw.Vs(), +m: Mm.Buffers, +r: Md.Rest, +most: U32, +n: U32, +eh: {Md.Has.host(most) == host : Bool}, +e: {W.Size(m, 1) == Some{n} : Sw.Mu()}, +f: Sw.Fine(n, m)) -> Hs.Moves(m, Su.Turn.sees(us, m, r, most)):
  match host eh:
    case True{} +eh0:
      Hs.moves(us, m, r, most, n, cap(most, eh0), e, f)
    case False{} +eh0:
      %bare(us, m, r, most, eh0) : Hs.Moves(m, _)
      ({==}, ({==}, (n, (e, f))))

# LEMMA
def moves(+us: Sw.Vs(), +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, h: Sound(Md.Cfg.on{us, m, b, r})) -> Hs.Moves(m, F.Sees(us, m, r, most)):
  (+n, (+e, +f)) = h
  moves.by(Md.Has.host(most), F.Full(us, most), m, r, most, n, {==}, e, f)

# LEMMA
def sound.start(+us: Sw.Vs(), +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +v: Mm.Buffers, e: F.Size.same(v, m, 1), h: Hp.Ex(U32, p => F.Pages(v, 1, p))) -> Sound(Md.Cfg.on{us, m, b, r}):
  (+p, hp) = h
  (+lp, +s) = hp
  +e1 = {(%Equal.sym(Sw.Mu(), W.Size(m, 1), W.Size(v, 1), e) : {_ == Some{U32.mul(p, 16384)} : Sw.Mu()}; s) : {W.Size(m, 1) == Some{U32.mul(p, 16384)} : Sw.Mu()}}
  (U32.mul(p, 16384), (e1, Sw.whole(m, p, (lp, e1))))
