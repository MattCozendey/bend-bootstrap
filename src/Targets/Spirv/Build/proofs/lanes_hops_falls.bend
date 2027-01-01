# Where the run falls, the lane says the trap
# ===========================================
#
# LAW falls: Falls.law of ./lanes_hops_walk.bend. The model ends without a result only behind a turn that was the last, and only where the word 0 is 6 (LEMMA fell of ./lanes_hops_trap.bend). The lane has the same word 0.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../shared/outcome.bend as Oc
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Link/proofs/ins.bend as I
import ../../Link/proofs/lane_start.bend as Ln
import ../../Link/proofs/ruled_ins_turns.bend as Itq
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/host/live.bend as Lv
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/mark.bend as Mk
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/serve.bend as Sr
import ../../Machine/proofs/host/sure.bend as Su
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/tail.bend as T
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_follow.bend as F
import ./lanes_follow_end.bend as Fe
import ./lanes_follow_same.bend as Fs
import ./lanes_follow_swells.bend as Sw
import ./lanes_hops_begin.bend as Hb
import ./lanes_hops_ends.bend as He
import ./lanes_hops_step.bend as Hq
import ./lanes_hops_trap.bend as Th
import ./lanes_hops_walk.bend as Hw
import ./lanes_state.bend as S
import ./lanes_track.bend as Tr

# A turn is no end
# ----------------

def turn(b: Nat, +vs: Tr.Vs(), +m: Mm.Buffers, +r: Md.Rest) -> Th.Ok(Md.Turn(b, vs, m, r)):
  match b:
    case 0n:
      {==}
    case 1n+p:
      Th.on(Me.Code.run(Ma.Turn(), 0, 0, 0, vs, m), p, r)

def turn.if(ok: Bool, +c: Md.Cfg, h: Th.Ok(c)) -> Th.Ok(Su.Turn.if(ok, c)):
  match ok:
    case True{}:
      h
    case False{}:
      {==}

def shut(s: Bool, c: Md.Cfg, h: Th.Ok(c)) -> Th.Ok(Su.Shut(s, c)):
  match s c h:
    case True{} Md.Cfg.on{_, _, _, _} _:
      {==}
    case True{} Md.Cfg.end{_} h0:
      h0
    case True{} Md.Cfg.bad{} _:
      {==}
    case False{} _ h0:
      h0

def on(+vs: Tr.Vs(), +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32) -> Th.Ok(Su.Turns.on(Su.Short(vs, most), F.Full(vs, most), m, b, r, most)):
  shut(Su.Short(vs, most), Su.Turn.on(F.Full(vs, most), m, Su.Turn.sees(F.Full(vs, most), m, r, most), b, r, most),
    turn.if(Su.Turn.fits(F.Full(vs, most), m, Su.Turn.sees(F.Full(vs, most), m, r, most), most) && Su.Turn.may(F.Full(vs, most), Su.Turn.sees(F.Full(vs, most), m, r, most), r),
      Md.Turn(b, F.Full(vs, most), Su.Turn.sees(F.Full(vs, most), m, r, most), r), turn(b, F.Full(vs, most), Su.Turn.sees(F.Full(vs, most), m, r, most), r)))

def ends(e: R.End(), +vs: Tr.Vs(), +b: Nat, +r: Md.Rest) -> Th.Ok(Mk.Ends(e, vs, b, r)):
  match e:
    case Some{Me.St{_, _}}:
      {==}
    case None{}:
      {==}

def marked(g: Bool, +vs: Tr.Vs(), +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +d: Md.Cfg, h: Th.Ok(d)) -> Th.Ok(Bool.pick(Md.Cfg, g, Mk.Mark(Md.Cfg.on{vs, m, b, r}), d)):
  match g:
    case True{}:
      turn.if(Mk.Calm(Me.Read(m, 0, 0)), Mk.Ends(Mk.Turn(vs, m), vs, b, Mk.Taken(r)), ends(Mk.Turn(vs, m), vs, b, Mk.Taken(r)))
    case False{}:
      h

# The machine runs no more, or its step is no end
# -----------------------------------------------

def Halts(+us: Tr.Vs(), +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32) -> Data:
  Gc.Alt(S.Vars.has(us, Ma.Run(), 0), Th.Ok(Su.Step(Md.Cfg.on{us, m, b, r}, most)))

def run.by(z: Bool, +w: Word(Nu.n32()), +us: Tr.Vs(), +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, +e: {Sr.Zero(Nu.n32(), w) == z : Bool}, +er: S.Vars.has(us, Ma.Run(), U32{w})) -> Halts(us, m, b, r, most):
  match z:
    case True{}:
      Inl{(%Sr.zero.is(Nu.n32(), w, e) : S.Vars.has(us, Ma.Run(), U32{_}); er)}
    case False{}:
      %Equal.sym(Maybe<&2, U32>, Me.At(U32, us, 0, 0), Some{U32{w}}, er) : Gc.Alt(S.Vars.has(us, Ma.Run(), 0), Th.Ok(Su.Step.on(_, us, m, b, r, most)))
      %Equal.sym(Md.Cfg, Su.Step.on(Some{U32{w}}, us, m, b, r, most), Su.Turns.on(Su.Short(us, most), F.Full(us, most), m, b, r, most), Sw.another(w, us, m, b, r, most, e)) : Gc.Alt(S.Vars.has(us, Ma.Run(), 0), Th.Ok(_))
      Inr{on(us, m, b, r, most)}

def run(x: Maybe<&2, U32>, +us: Tr.Vs(), +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, +e: {Me.At(U32, us, 0, 0) == x : Maybe<&2, U32>}) -> Halts(us, m, b, r, most):
  match x e:
    case Some{U32{+w}} e0:
      run.by(Sr.Zero(Nu.n32(), w), w, us, m, b, r, most, {==}, e0)
    case None{} +e0:
      %Equal.sym(Maybe<&2, U32>, Me.At(U32, us, 0, 0), None{}, e0) : Gc.Alt(S.Vars.has(us, Ma.Run(), 0), Th.Ok(Su.Step.on(_, us, m, b, r, most)))
      Inr{{==}}

# its word 0 is 6 when it ends without a result
def no(+c: Md.Cfg, +d: Md.Cfg, +e: {c == d : Md.Cfg}, +h: Th.Ok(c), +n: {Th.is_other(d) == False{} : Bool}) -> Empty:
  K.ft(Empty, Equal.trans(Bool, True{}, Th.is_other(d), False{}, (%e : {True{} == Th.is_other(_) : Bool}; Equal.sym(Bool, Th.is_other(c), True{}, h)), n))

def budget(+two: Nat, +left: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, o: Lv.Other, +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32) ->
  {Mk.Step(Md.Cfg.on{Lv.Vars(T.Kept{0, left, pc, fp, alt, sp, Gr.U(two), acc, m}, o), m, b, r}, most) == Mk.Step(Fe.Cfg(two, left, pc, fp, alt, sp, acc, o, m, r), most) : Md.Cfg}:
  match o:
    case Lv.Other{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def still(+two: Nat, +most: U32, +left: U32, +o: Lv.Other, d: S.Cpu, +us: Tr.Vs(), +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +bg: Lo.Big(m), +a: Fs.At(us, m, d, Gr.U(two), 0, left, o), h: {Mk.Step(Md.Cfg.on{us, m, b, r}, most) == Md.Cfg.end{Oc.Outcome.no_result{}} : Md.Cfg}) -> S.Control.is(m, 0, 6):
  match d a:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} +a0:
      Th.fell(two, most, left, pc, fp, alt, sp, acc, o, m, r, bg, Equal.trans(Md.Cfg, Mk.Step(Fe.Cfg(two, left, pc, fp, alt, sp, acc, o, m, r), most), Mk.Step(Md.Cfg.on{Lv.Vars(T.Kept{0, left, pc, fp, alt, sp, Gr.U(two), acc, m}, o), m, b, r}, most), Md.Cfg.end{Oc.Outcome.no_result{}},
        Equal.sym(Md.Cfg, Mk.Step(Md.Cfg.on{Lv.Vars(T.Kept{0, left, pc, fp, alt, sp, Gr.U(two), acc, m}, o), m, b, r}, most), Mk.Step(Fe.Cfg(two, left, pc, fp, alt, sp, acc, o, m, r), most), budget(two, left, pc, fp, alt, sp, acc, o, m, b, r, most)), (%a0 : {Mk.Step(Md.Cfg.on{_, m, b, r}, most) == Md.Cfg.end{Oc.Outcome.no_result{}} : Md.Cfg}; h)))

def formed(+two: Nat, +most: U32, +d: S.Cpu, +us: Tr.Vs(), +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +bg: Lo.Big(m), +h: {Mk.Step(Md.Cfg.on{us, m, b, r}, most) == Md.Cfg.end{Oc.Outcome.no_result{}} : Md.Cfg}, e: Sigma<&2, &2, U32, left => Sigma<&2, &2, Lv.Other, o => Fs.At(us, m, d, Gr.U(two), 0, left, o)>>) -> S.Control.is(m, 0, 6):
  (+left, (+o, +a)) = e
  still(two, most, left, o, d, us, m, b, r, bg, a, h)

def six(+two: Nat, +most: U32, +d: S.Cpu, +us: Tr.Vs(), +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +bg: Lo.Big(m), +f: Tr.From(two, us, d), +h: {Mk.Step(Md.Cfg.on{us, m, b, r}, most) == Md.Cfg.end{Oc.Outcome.no_result{}} : Md.Cfg}, g: Halts(us, m, b, r, most)) -> S.Control.is(m, 0, 6):
  match g:
    case Inl{+e}:
      formed(two, most, d, us, m, b, r, bg, h, Fs.at(us, m, d, two, 0, f, e))
    case Inr{+k}:
      Empty.absurd(S.Control.is(m, 0, 6), no(Mk.Step(Md.Cfg.on{us, m, b, r}, most), Md.Cfg.end{Oc.Outcome.no_result{}}, h, marked(Mk.Cfg.mark(Md.Cfg.on{us, m, b, r}), us, m, b, r, Su.Step(Md.Cfg.on{us, m, b, r}, most), k), {==}))

# LAW Falls.law of ./lanes_hops_walk.bend
def at(c: Md.Cfg, +ev: I.Env, +nr: Ck.Rule, +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, me: F.Meets(Hq.Two(ev), I.Env.most(ev), waits, c, d, v), i: Hq.Inv(ev, waits, v, c), f: Itq.Falls(nr, ev, c)) -> S.Control.is(v, 0, 6):
  match c me i f:
    case Md.Cfg.on{+us, +m, +b, +r} Tuple{+fr, +al} Tuple{Tuple{+sl, _}, _} Tuple{_, Tuple{_, +h}}:
      Hb.read(Hq.Two(ev), F.Asked(v), waits, m, v, He.ctl(I.Env.top(ev), I.Env.most(ev), waits, m, v, al, sl), 0, 6, {==}, six(Hq.Two(ev), I.Env.most(ev), d, us, m, b, r, Hq.big(I.Env.top(ev), m, v, I.Env.most(ev), waits, al, sl), fr, h, run(Me.At(U32, us, 0, 0), us, m, b, r, I.Env.most(ev), {==})))
    case Md.Cfg.end{_} e _ _:
      Empty.absurd(S.Control.is(v, 0, 6), e)
    case Md.Cfg.bad{} e _ _:
      Empty.absurd(S.Control.is(v, 0, 6), e)

def falls() -> Hw.Falls.law():
  +ev => +nr => +waits => +c => +d => +v => me => i => f => at(c, ev, nr, waits, d, v, me, i, f)
