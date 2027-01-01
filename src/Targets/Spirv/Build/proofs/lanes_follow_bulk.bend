# LAW, found: a turn with the cells beside the step of the model
# ==============================================================
#
# Bulk.law of ./lanes_follow_way.bend. At a mark of Rt.scan or Rt.slide, and with the flag in its round, the model makes the turn with the cells. The lane makes the same one (./lanes_follow_marks.bend), and this is the turn that it made
# (./lanes_follow_cells.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/turn_same.bend as Ts
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/bulk_slide.bend as Bs
import ../../Machine/proofs/lane_mark_same.bend as Lm
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/sure.bend as Su
import ../../Machine/proofs/host/mark.bend as Mk
import ../../Machine/proofs/host/rule.bend as Qr
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_track.bend as Tr
import ./lanes_follow.bend as F
import ./lanes_like.bend as L
import ./lanes_follow_way.bend as Fw
import ./lanes_follow_same.bend as Fs
import ./lanes_follow_end.bend as Fe
import ./lanes_follow_run.bend as Fr
import ./lanes_follow_near.bend as Fn
import ./lanes_follow_blind.bend as Fb
import ./lanes_follow_plain.bend as Fp
import ./lanes_follow_turn.bend as Ft
import ./lanes_follow_marks.bend as Fm
import ./lanes_follow_cells.bend as Fc

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def Good(c: Md.Cfg) -> Data:
  Fw.Good(c)

# The mark
# --------

def Words(+x: Mu(), +y: Mu()) -> Data:
  K.P2({x == Some{189} : Mu()}, Sigma<&2, &2, U32, k => K.P2({y == Some{k} : Mu()}, Lm.Two(k))>)

def number(a: Bool, +k: U32, +e: {U32.is_eq(k, 1) == a : Bool}, h: Yes(a || U32.is_eq(k, 2))) -> Lm.Two(k):
  match a:
    case True{}:
      Inl{Q.eq.of(k, 1, e)}
    case False{}:
      Inr{Q.eq.of(k, 2, h)}

def words(x: Mu(), y: Mu(), h: Yes(Mk.Is.mark(x, y))) -> Words(x, y):
  match x y h:
    case None{} _ h0:
      K.ff(Words(None{}, y), h0)
    case Some{+a} None{} h0:
      K.ff(Words(Some{a}, None{}), h0)
    case Some{+a} Some{+k} +h0:
      (Equal.cong(U32, Mu(), z => Some{z}, a, 189, Q.eq.of(a, 189, K.and.l(U32.is_eq(a, 189), U32.is_eq(k, 1) || U32.is_eq(k, 2), h0))), (k, ({==}, number(U32.is_eq(k, 1), k, {==}, K.and.r(U32.is_eq(a, 189), U32.is_eq(k, 1) || U32.is_eq(k, 2), h0)))))

def pc.of(+us: Tr.Vs(), d: S.Cpu, c: S.Vars.cpu(us, d)) -> S.Vars.has(us, Ma.Pc(), F.Cpu.pc(d)):
  match d c:
    case S.Cpu{_, _, _, _, _} Tuple{a, _}:
      a

def at.same(+m: Mm.Buffers, +v: Mm.Buffers, +pc: U32, +e3: {Mm.Buffers.at(m, 3) == Mm.Buffers.at(v, 3) : Maybe<&2, Mm.Buffer>}, h: Yes(Mk.At(v, pc))) -> Yes(Mk.At(m, pc)):
  %Equal.sym(Mu(), Me.Read(m, 3, pc), Me.Read(v, 3, pc), Fp.code.same(m, v, pc, e3)) : Yes(Mk.Is.mark(_, Me.Read(m, 3, U32.add(pc, 1))))
  %Equal.sym(Mu(), Me.Read(m, 3, U32.add(pc, 1)), Me.Read(v, 3, U32.add(pc, 1)), Fp.code.same(m, v, U32.add(pc, 1), e3)) : Yes(Mk.Is.mark(Me.Read(v, 3, pc), _))
  h

def chosen(+us: Tr.Vs(), +m: Mm.Buffers, +r: Md.Rest, +pc: U32, +h1: S.Vars.has(us, Ma.Run(), 1), +hp: S.Vars.has(us, Ma.Pc(), pc), +fl: Yes(Mk.Flag(r)), +a: Yes(Mk.At(m, pc))) -> Yes(Mk.Cfg.mark(Md.Cfg.on{us, m, 1n, r})):
  %Equal.sym(Mu(), Me.At(U32, us, 0, 0), Some{1}, h1) : Yes(Mk.Run.mark(_, Mk.Vars.mark(us, m) && Mk.Chosen(us, m, r)))
  %Equal.sym(Mu(), Me.At(U32, us, Ma.Pc(), 0), Some{pc}, hp) : Yes(Mk.Run.mark(Some{1}, Mk.At.of(m, _) && Mk.Chosen(us, m, r)))
  %Equal.sym(Bool, Mk.At(m, pc), True{}, a) : Yes(Mk.Run.mark(Some{1}, _ && Mk.Chosen(us, m, r)))
  %Equal.sym(Bool, Mk.Flag(r), True{}, fl) : Yes(Mk.Run.mark(Some{1}, True{} && (_ || Bool.not(Mk.Whole(m, Mk.Two.of(us))))))
  {==}

# The step of the model
# ---------------------

def Ran(+e: R.End()) -> Data:
  Sigma<&2, &2, Tr.Vs(), ws => Sigma<&2, &2, Mm.Buffers, m => {e == Some{Me.St{ws, m}} : R.End()}>>

def ran(e: R.End(), +us: Tr.Vs(), +b: Nat, +r: Md.Rest, h: Good(Mk.Ends(e, us, b, r))) -> Ran(e):
  match e:
    case None{}:
      K.ft(Ran(None{}), h)
    case Some{Me.St{+ws, +m}}:
      (ws, (m, {==}))

def Made(+zo: Qr.Rule, +us: Tr.Vs(), +m: Mm.Buffers, +b: Nat, +r: Md.Rest) -> Data:
  K.P2(Yes(Mk.Mark.may(Qr.Rule.zo(zo), Md.Cfg.on{us, m, b, r}, Mk.Mark(Md.Cfg.on{us, m, b, r}))), K.P2(Yes(Mk.Calm(Me.Read(m, 0, 0))), Ran(Mk.Turn(us, m))))

def steps(+q: Qr.Rule, +us: Tr.Vs(), +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, +mk: Yes(Mk.Cfg.mark(Md.Cfg.on{us, m, b, r})), h: Good(Qr.Step(q, Md.Cfg.on{us, m, b, r}, most))) -> Made(q, us, m, b, r):
  +c = {Md.Cfg.on{us, m, b, r} : Md.Cfg}
  +k = {(%mk : Good(Qr.Step.if(_, q, c, most)); h) : Good(Su.Turn.if(Mk.Mark.may(Qr.Rule.zo(q), c, Mk.Mark(c)), Mk.Mark(c)))}
  +k2 = {(%Fs.if.same(Mk.Mark.may(Qr.Rule.zo(q), c, Mk.Mark(c)), Mk.Mark(c), k) : Good(_); k) : Good(Su.Turn.if(Mk.Calm(Me.Read(m, 0, 0)), Mk.Ends(Mk.Turn(us, m), us, b, Mk.Taken(r))))}
  (Fs.if.ok(Mk.Mark.may(Qr.Rule.zo(q), c, Mk.Mark(c)), Mk.Mark(c), k), (Fs.if.ok(Mk.Calm(Me.Read(m, 0, 0)), Mk.Ends(Mk.Turn(us, m), us, b, Mk.Taken(r)), k2),
    ran(Mk.Turn(us, m), us, b, Mk.Taken(r), (%Fs.if.same(Mk.Calm(Me.Read(m, 0, 0)), Mk.Ends(Mk.Turn(us, m), us, b, Mk.Taken(r)), k2) : Good(_); k2))))

def mark.is(+us: Tr.Vs(), +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +ws: Tr.Vs(), +m2: Mm.Buffers, +ca: Yes(Mk.Calm(Me.Read(m, 0, 0))), +e: {Mk.Turn(us, m) == Some{Me.St{ws, m2}} : R.End()}) -> {Mk.Mark(Md.Cfg.on{us, m, b, r}) == Md.Cfg.on{Mk.Regs(us, ws), m2, b, Mk.Taken(r)} : Md.Cfg}:
  %Equal.sym(Bool, Mk.Calm(Me.Read(m, 0, 0)), True{}, ca) : {Su.Turn.if(_, Mk.Ends(Mk.Turn(us, m), us, b, Mk.Taken(r))) == Md.Cfg.on{Mk.Regs(us, ws), m2, b, Mk.Taken(r)} : Md.Cfg}
  %Equal.sym(R.End(), Mk.Turn(us, m), Some{Me.St{ws, m2}}, e) : {Mk.Ends(_, us, b, Mk.Taken(r)) == Md.Cfg.on{Mk.Regs(us, ws), m2, b, Mk.Taken(r)} : Md.Cfg}
  {==}

def touches.of(+zo: Ck.Rule, +us: Tr.Vs(), +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +d: Md.Cfg, +us2: Tr.Vs(), +m2: Mm.Buffers, +b2: Nat, +r2: Md.Rest, +e: {d == Md.Cfg.on{us2, m2, b2, r2} : Md.Cfg}, h: Yes(Mk.Mark.may(zo, Md.Cfg.on{us, m, b, r}, d))) -> Yes(Mk.Touches.may(Mk.Turn.touches(us, m))):
  K.and.r(Mk.Mem.kept(zo, m, m2), Mk.Touches.may(Mk.Turn.touches(us, m)), (%e : Yes(Mk.Mark.may(zo, Md.Cfg.on{us, m, b, r}, _)); h))

# The variables behind it
# -----------------------

def has.with(+vs: Tr.Vs(), +i: U32, +k: U32, +x: U32, +y: U32, +n: {U32.is_eq(i, k) == False{} : Bool}, h: S.Vars.has(vs, k, y)) -> S.Vars.has(Me.With(U32, vs, i, 0, x), k, y):
  Fr.has.with(vs, i, k, x, y, n, h)

def W(+vs: Tr.Vs(), +i: U32, +x: U32) -> Tr.Vs():
  Me.With(U32, vs, i, 0, x)

def Moved(+two: Nat, +us: Tr.Vs(), +d: S.Cpu) -> Data:
  K.P2(Tr.From(two, us, d), K.P2(S.Vars.has(us, Ma.Run(), 1), K.P2(S.Vars.has(us, Ma.Left(), 0), S.Vars.has(us, Ma.Next(), 1))))

def regs.at(+two: Nat, +us: Tr.Vs(), +pc0: U32, +fp0: U32, +alt0: U32, +sp0: U32, +acc0: U32, +x0: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +fu: Gt.Full(us), +a: S.Vars.has(us, Ma.Pc(), pc0), +b: S.Vars.has(us, Ma.Fp(), fp0), +e: S.Vars.has(us, Ma.Alt(), alt0), +f: S.Vars.has(us, Ma.Sp(), sp0), +g: S.Vars.has(us, Ma.Acc(), acc0), +nx: S.Vars.has(us, Ma.Next(), x0), +t: S.Vars.has(us, Ma.Two(), Gr.U(two)), +r1: S.Vars.has(us, Ma.Run(), 1), +l0: S.Vars.has(us, Ma.Left(), 0)) ->
  Moved(two, W(W(W(W(W(W(us, Ma.Pc(), pc), Ma.Fp(), fp), Ma.Alt(), alt), Ma.Sp(), sp), Ma.Acc(), acc), Ma.Next(), 1), S.Cpu{pc, fp, alt, sp, acc}):
  ((Ts.full.with(W(W(W(W(W(us, Ma.Pc(), pc), Ma.Fp(), fp), Ma.Alt(), alt), Ma.Sp(), sp), Ma.Acc(), acc), Ma.Next(), 1, Ts.full.with(W(W(W(W(us, Ma.Pc(), pc), Ma.Fp(), fp), Ma.Alt(), alt), Ma.Sp(), sp), Ma.Acc(), acc, Ts.full.with(W(W(W(us, Ma.Pc(), pc), Ma.Fp(), fp), Ma.Alt(), alt), Ma.Sp(), sp, Ts.full.with(W(W(us, Ma.Pc(), pc), Ma.Fp(), fp), Ma.Alt(), alt, Ts.full.with(W(us, Ma.Pc(), pc), Ma.Fp(), fp, Ts.full.with(us, Ma.Pc(), pc, fu)))))), ((has.with(W(W(W(W(W(us, Ma.Pc(), pc), Ma.Fp(), fp), Ma.Alt(), alt), Ma.Sp(), sp), Ma.Acc(), acc), Ma.Next(), Ma.Pc(), 1, pc, {==}, has.with(W(W(W(W(us, Ma.Pc(), pc), Ma.Fp(), fp), Ma.Alt(), alt), Ma.Sp(), sp), Ma.Acc(), Ma.Pc(), acc, pc, {==}, has.with(W(W(W(us, Ma.Pc(), pc), Ma.Fp(), fp), Ma.Alt(), alt), Ma.Sp(), Ma.Pc(), sp, pc, {==}, has.with(W(W(us, Ma.Pc(), pc), Ma.Fp(), fp), Ma.Alt(), Ma.Pc(), alt, pc, {==}, has.with(W(us, Ma.Pc(), pc), Ma.Fp(), Ma.Pc(), fp, pc, {==}, Bs.with.same(us, Ma.Pc(), 0, pc, pc0, a)))))), (has.with(W(W(W(W(W(us, Ma.Pc(), pc), Ma.Fp(), fp), Ma.Alt(), alt), Ma.Sp(), sp), Ma.Acc(), acc), Ma.Next(), Ma.Fp(), 1, fp, {==}, has.with(W(W(W(W(us, Ma.Pc(), pc), Ma.Fp(), fp), Ma.Alt(), alt), Ma.Sp(), sp), Ma.Acc(), Ma.Fp(), acc, fp, {==}, has.with(W(W(W(us, Ma.Pc(), pc), Ma.Fp(), fp), Ma.Alt(), alt), Ma.Sp(), Ma.Fp(), sp, fp, {==}, has.with(W(W(us, Ma.Pc(), pc), Ma.Fp(), fp), Ma.Alt(), Ma.Fp(), alt, fp, {==}, Bs.with.same(W(us, Ma.Pc(), pc), Ma.Fp(), 0, fp, fp0, has.with(us, Ma.Pc(), Ma.Fp(), pc, fp0, {==}, b)))))), (has.with(W(W(W(W(W(us, Ma.Pc(), pc), Ma.Fp(), fp), Ma.Alt(), alt), Ma.Sp(), sp), Ma.Acc(), acc), Ma.Next(), Ma.Alt(), 1, alt, {==}, has.with(W(W(W(W(us, Ma.Pc(), pc), Ma.Fp(), fp), Ma.Alt(), alt), Ma.Sp(), sp), Ma.Acc(), Ma.Alt(), acc, alt, {==}, has.with(W(W(W(us, Ma.Pc(), pc), Ma.Fp(), fp), Ma.Alt(), alt), Ma.Sp(), Ma.Alt(), sp, alt, {==}, Bs.with.same(W(W(us, Ma.Pc(), pc), Ma.Fp(), fp), Ma.Alt(), 0, alt, alt0, has.with(W(us, Ma.Pc(), pc), Ma.Fp(), Ma.Alt(), fp, alt0, {==}, has.with(us, Ma.Pc(), Ma.Alt(), pc, alt0, {==}, e)))))), (has.with(W(W(W(W(W(us, Ma.Pc(), pc), Ma.Fp(), fp), Ma.Alt(), alt), Ma.Sp(), sp), Ma.Acc(), acc), Ma.Next(), Ma.Sp(), 1, sp, {==}, has.with(W(W(W(W(us, Ma.Pc(), pc), Ma.Fp(), fp), Ma.Alt(), alt), Ma.Sp(), sp), Ma.Acc(), Ma.Sp(), acc, sp, {==}, Bs.with.same(W(W(W(us, Ma.Pc(), pc), Ma.Fp(), fp), Ma.Alt(), alt), Ma.Sp(), 0, sp, sp0, has.with(W(W(us, Ma.Pc(), pc), Ma.Fp(), fp), Ma.Alt(), Ma.Sp(), alt, sp0, {==}, has.with(W(us, Ma.Pc(), pc), Ma.Fp(), Ma.Sp(), fp, sp0, {==}, has.with(us, Ma.Pc(), Ma.Sp(), pc, sp0, {==}, f)))))), has.with(W(W(W(W(W(us, Ma.Pc(), pc), Ma.Fp(), fp), Ma.Alt(), alt), Ma.Sp(), sp), Ma.Acc(), acc), Ma.Next(), Ma.Acc(), 1, acc, {==}, Bs.with.same(W(W(W(W(us, Ma.Pc(), pc), Ma.Fp(), fp), Ma.Alt(), alt), Ma.Sp(), sp), Ma.Acc(), 0, acc, acc0, has.with(W(W(W(us, Ma.Pc(), pc), Ma.Fp(), fp), Ma.Alt(), alt), Ma.Sp(), Ma.Acc(), sp, acc0, {==}, has.with(W(W(us, Ma.Pc(), pc), Ma.Fp(), fp), Ma.Alt(), Ma.Acc(), alt, acc0, {==}, has.with(W(us, Ma.Pc(), pc), Ma.Fp(), Ma.Acc(), fp, acc0, {==}, has.with(us, Ma.Pc(), Ma.Acc(), pc, acc0, {==}, g)))))))))), has.with(W(W(W(W(W(us, Ma.Pc(), pc), Ma.Fp(), fp), Ma.Alt(), alt), Ma.Sp(), sp), Ma.Acc(), acc), Ma.Next(), Ma.Two(), 1, Gr.U(two), {==}, has.with(W(W(W(W(us, Ma.Pc(), pc), Ma.Fp(), fp), Ma.Alt(), alt), Ma.Sp(), sp), Ma.Acc(), Ma.Two(), acc, Gr.U(two), {==}, has.with(W(W(W(us, Ma.Pc(), pc), Ma.Fp(), fp), Ma.Alt(), alt), Ma.Sp(), Ma.Two(), sp, Gr.U(two), {==}, has.with(W(W(us, Ma.Pc(), pc), Ma.Fp(), fp), Ma.Alt(), Ma.Two(), alt, Gr.U(two), {==}, has.with(W(us, Ma.Pc(), pc), Ma.Fp(), Ma.Two(), fp, Gr.U(two), {==}, has.with(us, Ma.Pc(), Ma.Two(), pc, Gr.U(two), {==}, t)))))))), (has.with(W(W(W(W(W(us, Ma.Pc(), pc), Ma.Fp(), fp), Ma.Alt(), alt), Ma.Sp(), sp), Ma.Acc(), acc), Ma.Next(), Ma.Run(), 1, 1, {==}, has.with(W(W(W(W(us, Ma.Pc(), pc), Ma.Fp(), fp), Ma.Alt(), alt), Ma.Sp(), sp), Ma.Acc(), Ma.Run(), acc, 1, {==}, has.with(W(W(W(us, Ma.Pc(), pc), Ma.Fp(), fp), Ma.Alt(), alt), Ma.Sp(), Ma.Run(), sp, 1, {==}, has.with(W(W(us, Ma.Pc(), pc), Ma.Fp(), fp), Ma.Alt(), Ma.Run(), alt, 1, {==}, has.with(W(us, Ma.Pc(), pc), Ma.Fp(), Ma.Run(), fp, 1, {==}, has.with(us, Ma.Pc(), Ma.Run(), pc, 1, {==}, r1)))))), (has.with(W(W(W(W(W(us, Ma.Pc(), pc), Ma.Fp(), fp), Ma.Alt(), alt), Ma.Sp(), sp), Ma.Acc(), acc), Ma.Next(), Ma.Left(), 1, 0, {==}, has.with(W(W(W(W(us, Ma.Pc(), pc), Ma.Fp(), fp), Ma.Alt(), alt), Ma.Sp(), sp), Ma.Acc(), Ma.Left(), acc, 0, {==}, has.with(W(W(W(us, Ma.Pc(), pc), Ma.Fp(), fp), Ma.Alt(), alt), Ma.Sp(), Ma.Left(), sp, 0, {==}, has.with(W(W(us, Ma.Pc(), pc), Ma.Fp(), fp), Ma.Alt(), Ma.Left(), alt, 0, {==}, has.with(W(us, Ma.Pc(), pc), Ma.Fp(), Ma.Left(), fp, 0, {==}, has.with(us, Ma.Pc(), Ma.Left(), pc, 0, {==}, l0)))))), Bs.with.same(W(W(W(W(W(us, Ma.Pc(), pc), Ma.Fp(), fp), Ma.Alt(), alt), Ma.Sp(), sp), Ma.Acc(), acc), Ma.Next(), 0, 1, x0, has.with(W(W(W(W(us, Ma.Pc(), pc), Ma.Fp(), fp), Ma.Alt(), alt), Ma.Sp(), sp), Ma.Acc(), Ma.Next(), acc, x0, {==}, has.with(W(W(W(us, Ma.Pc(), pc), Ma.Fp(), fp), Ma.Alt(), alt), Ma.Sp(), Ma.Next(), sp, x0, {==}, has.with(W(W(us, Ma.Pc(), pc), Ma.Fp(), fp), Ma.Alt(), Ma.Next(), alt, x0, {==}, has.with(W(us, Ma.Pc(), pc), Ma.Fp(), Ma.Next(), fp, x0, {==}, has.with(us, Ma.Pc(), Ma.Next(), pc, x0, {==}, nx)))))))))

def var.is(+ws: Tr.Vs(), +i: U32, +x: U32, h: S.Vars.has(ws, i, x)) -> {x == Mk.Var(ws, i) : U32}:
  %Equal.sym(Mu(), Me.At(U32, ws, i, 0), Some{x}, h) : {x == Maybe.default(&2, U32, _, 0) : U32}
  {==}

def regs(+two: Nat, +us: Tr.Vs(), d: S.Cpu, +x0: U32, d1: S.Cpu, +ws: Tr.Vs(), f: Tr.From(two, us, d), c: S.Vars.cpu(ws, d1), +r1: S.Vars.has(us, Ma.Run(), 1), +l0: S.Vars.has(us, Ma.Left(), 0), +nx: S.Vars.has(us, Ma.Next(), x0)) -> Moved(two, Mk.Regs(us, ws), d1):
  match d d1 f c:
    case S.Cpu{+pc0, +fp0, +alt0, +sp0, +acc0} S.Cpu{+pc, +fp, +alt, +sp, +acc} Tuple{+fu, Tuple{Tuple{+a, Tuple{+b, Tuple{+e, Tuple{+f, +g}}}}, +t}} Tuple{+c1, Tuple{+c2, Tuple{+c3, Tuple{+c4, +c5}}}}:
      %var.is(ws, Ma.Pc(), pc, c1) : Moved(two, W(W(W(W(W(W(us, Ma.Pc(), _), Ma.Fp(), Mk.Var(ws, Ma.Fp())), Ma.Alt(), Mk.Var(ws, Ma.Alt())), Ma.Sp(), Mk.Var(ws, Ma.Sp())), Ma.Acc(), Mk.Var(ws, Ma.Acc())), Ma.Next(), 1), S.Cpu{pc, fp, alt, sp, acc})
      %var.is(ws, Ma.Fp(), fp, c2) : Moved(two, W(W(W(W(W(W(us, Ma.Pc(), pc), Ma.Fp(), _), Ma.Alt(), Mk.Var(ws, Ma.Alt())), Ma.Sp(), Mk.Var(ws, Ma.Sp())), Ma.Acc(), Mk.Var(ws, Ma.Acc())), Ma.Next(), 1), S.Cpu{pc, fp, alt, sp, acc})
      %var.is(ws, Ma.Alt(), alt, c3) : Moved(two, W(W(W(W(W(W(us, Ma.Pc(), pc), Ma.Fp(), fp), Ma.Alt(), _), Ma.Sp(), Mk.Var(ws, Ma.Sp())), Ma.Acc(), Mk.Var(ws, Ma.Acc())), Ma.Next(), 1), S.Cpu{pc, fp, alt, sp, acc})
      %var.is(ws, Ma.Sp(), sp, c4) : Moved(two, W(W(W(W(W(W(us, Ma.Pc(), pc), Ma.Fp(), fp), Ma.Alt(), alt), Ma.Sp(), _), Ma.Acc(), Mk.Var(ws, Ma.Acc())), Ma.Next(), 1), S.Cpu{pc, fp, alt, sp, acc})
      %var.is(ws, Ma.Acc(), acc, c5) : Moved(two, W(W(W(W(W(W(us, Ma.Pc(), pc), Ma.Fp(), fp), Ma.Alt(), alt), Ma.Sp(), sp), Ma.Acc(), _), Ma.Next(), 1), S.Cpu{pc, fp, alt, sp, acc})
      regs.at(two, us, pc0, fp0, alt0, sp0, acc0, x0, pc, fp, alt, sp, acc, fu, a, b, e, f, g, nx, t, r1, l0)

# LAW
# ---

def Rest(+ts: Fw.Rs(), +gs: Fw.Grants(), +xs: Md.Bytes(), +x: List<&2, Word(8n)>, +qs: Md.Bytes()) -> Md.Rest:
  Md.Rest{Con{Fw.Rd(Fw.Nought(), True{}), ts}, gs, xs, Con{x, qs}}

def Own(+us: Tr.Vs()) -> Tr.Vs():
  List.append(&2, U32, us, Mk.Owns(Mk.Two(us)))

def ready.of(+two: Nat, +most: U32, +n: Nat, +hs: L.Hs(), +c: Md.Cfg, +us2: Tr.Vs(), +m2: Mm.Buffers, +ts: Fw.Rs(), +gs: Fw.Grants(), +xs: Md.Bytes(), +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +d1: S.Cpu, +u: Mm.Buffers, +e: {Mk.Step(c, most) == Fw.On(us2, m2, 1n, ts, gs, xs, Con{x, qs}) : Md.Cfg}, +sm: L.Sim(Md.Has.host(most), two, n, False{}, hs, m2, u), +u0: S.Control.is(u, 0, 0), g: Moved(two, us2, d1)) -> Fw.To.ready(two, most, n, False{}, hs, c, ts, gs, xs, Con{x, qs}, d1, u):
  (f, g1) = g
  (r1, g2) = g1
  (us2, (m2, (e, (f, (sm, ((u0, r1), g2))))))

def done(+two: Nat, +most: U32, +n: Nat, +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +q: Qr.Rule, +hs: L.Hs(), +us: Tr.Vs(), +m: Mm.Buffers, +ts: Fw.Rs(), +gs: Fw.Grants(), +xs: Md.Bytes(), +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +ws: Tr.Vs(), +m2: Mm.Buffers, +y: Mm.Buffers, +tr: Tr.Step(Tr.Act.bulk{d1, u}, two, d, v, d1, u, Nil{}), +same: Fw.Same(q, Md.Cfg.on{us, m, 1n, Rest(ts, gs, xs, x, qs)}, most), +mk: Yes(Mk.Cfg.mark(Md.Cfg.on{us, m, 1n, Rest(ts, gs, xs, x, qs)})), +eq: {Mk.Step(Md.Cfg.on{us, m, 1n, Rest(ts, gs, xs, x, qs)}, most) == Md.Cfg.on{Mk.Regs(us, ws), m2, 1n, Md.Rest{ts, gs, xs, Con{x, qs}}} : Md.Cfg}, +f: Tr.From(two, us, d), +r1: S.Vars.has(us, Ma.Run(), 1), +l0: S.Vars.has(us, Ma.Left(), 0), +nx: S.Vars.has(us, Ma.Next(), Bool.pick(U32, waits, 0, 1)),
  +run: Fm.Runs(Own(us), m, ws, m2), +ry: Fm.Runs(Own(us), v, ws, y), +t: {Fm.Touches(Own(us), v) == Fm.Touches(Own(us), m) : T.Touches()}, +sm: L.Sim(Md.Has.host(most), two, n, False{}, hs, m2, y), +y0: S.Control.is(y, 0, 0), e: Fc.Ends(u, y, ws, d1)) -> K.P2(Fw.Same(q, Md.Cfg.on{us, m, 1n, Rest(ts, gs, xs, x, qs)}, most), K.P2(F.Bulk.both(two, most, Md.Cfg.on{us, m, 1n, Rest(ts, gs, xs, x, qs)}, d, v, d1, u), Fw.To.ready(two, most, n, False{}, hs, Md.Cfg.on{us, m, 1n, Rest(ts, gs, xs, x, qs)}, ts, gs, xs, Con{x, qs}, d1, u))):
  (+ey, +c1) = e
  (same, ((us, (m, (1n, (Rest(ts, gs, xs, x, qs), (ws, (m2, (({==}, (mk, eq)), ((f, c1), ((run, (%ey : Fm.Runs(Own(us), v, ws, _); ry)), (tr, t)))))))))),
    ready.of(two, most, n, hs, Md.Cfg.on{us, m, 1n, Rest(ts, gs, xs, x, qs)}, Mk.Regs(us, ws), m2, ts, gs, xs, x, qs, d1, u, eq, (%ey : L.Sim(Md.Has.host(most), two, n, False{}, hs, m2, _); sm), (%ey : S.Control.is(_, 0, 0); y0), regs(two, us, d, Bool.pick(U32, waits, 0, 1), d1, ws, f, c1, r1, l0, nx))))

# the turn that the lane made
def made(+two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +us: Tr.Vs(), +ws: Tr.Vs(), +y: Mm.Buffers, +f: Tr.From(two, us, d), +tw: {Mk.Two(us) == two : Nat}, +run: Fm.Runs(Own(us), v, ws, y), w: Words(Me.Read(v, 3, F.Cpu.pc(d)), Me.Read(v, 3, U32.add(F.Cpu.pc(d), 1))), tr: Hp.Ex(Tr.Vs(), vs => Hp.Ex(Tr.Vs(), zs => Gc.And(Tr.From(two, vs, d), Gc.And(N.Bulk(two, vs, v, zs, u), S.Vars.cpu(zs, d1)))))) -> Fc.Ends(u, y, ws, d1):
  (+c, w1) = w
  (+k, w2) = w1
  (+ck, +t) = w2
  (+vs, t1) = tr
  (+zs, t2) = t1
  (+f0, t3) = t2
  (+b, +cz) = t3
  Fc.same(k, F.Cpu.pc(d), two, vs, us, v, zs, u, ws, y, d1, Fb.full.of(two, vs, d, f0), Fb.full.of(two, us, d, f), Fb.agree(two, vs, us, d, f0, f), pc.of(vs, d, K.p2.fst(S.Vars.cpu(vs, d), S.Vars.has(vs, Ma.Two(), Gr.U(two)), K.p2.snd(Gt.Full(vs), K.P2(S.Vars.cpu(vs, d), S.Vars.has(vs, Ma.Two(), Gr.U(two))), f0))), c, t, ck, cz, (%tw : Fm.Runs(List.append(&2, U32, us, Mk.Owns(_)), v, ws, y); run), b)

def gone(+two: Nat, +most: U32, +n: Nat, +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +q: Qr.Rule, +hs: L.Hs(), +us: Tr.Vs(), +m: Mm.Buffers, +ts: Fw.Rs(), +gs: Fw.Grants(), +xs: Md.Bytes(), +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +ws: Tr.Vs(), +m2: Mm.Buffers, +tr: Tr.Step(Tr.Act.bulk{d1, u}, two, d, v, d1, u, Nil{}), +wd: Words(Me.Read(v, 3, F.Cpu.pc(d)), Me.Read(v, 3, U32.add(F.Cpu.pc(d), 1))), +tw: {Mk.Two(us) == two : Nat}, +same: Fw.Same(q, Md.Cfg.on{us, m, 1n, Rest(ts, gs, xs, x, qs)}, most), +mk: Yes(Mk.Cfg.mark(Md.Cfg.on{us, m, 1n, Rest(ts, gs, xs, x, qs)})), +eq: {Mk.Step(Md.Cfg.on{us, m, 1n, Rest(ts, gs, xs, x, qs)}, most) == Md.Cfg.on{Mk.Regs(us, ws), m2, 1n, Md.Rest{ts, gs, xs, Con{x, qs}}} : Md.Cfg}, +f: Tr.From(two, us, d), +v0: S.Control.is(v, 0, 0), +r1: S.Vars.has(us, Ma.Run(), 1), +l0: S.Vars.has(us, Ma.Left(), 0), +nx: S.Vars.has(us, Ma.Next(), Bool.pick(U32, waits, 0, 1)),
  +run: Fm.Runs(Own(us), m, ws, m2), +may: Yes(Mk.Touches.may(Fm.Touches(Own(us), m))), g: Fm.Goes(Md.Has.host(most), two, n, hs, v, m, Own(us), ws, m2)) -> K.P2(Fw.Same(q, Md.Cfg.on{us, m, 1n, Rest(ts, gs, xs, x, qs)}, most), K.P2(F.Bulk.both(two, most, Md.Cfg.on{us, m, 1n, Rest(ts, gs, xs, x, qs)}, d, v, d1, u), Fw.To.ready(two, most, n, False{}, hs, Md.Cfg.on{us, m, 1n, Rest(ts, gs, xs, x, qs)}, ts, gs, xs, Con{x, qs}, d1, u))):
  (+y, g1) = g
  (+ry, g2) = g1
  (+t, +sm) = g2
  done(two, most, n, waits, d, v, d1, u, q, hs, us, m, ts, gs, xs, x, qs, ws, m2, y, tr, same, mk, eq, f, r1, l0, nx, run, ry, t, sm, Equal.trans(Mu(), Me.Read(y, 0, 0), Me.Read(v, 0, 0), Some{0}, Fm.stays(Own(us), v, ws, y, 0, ry, {==}, (%Equal.sym(T.Touches(), Fm.Touches(Own(us), v), Fm.Touches(Own(us), m), t) : Yes(Mk.Touches.may(_)); may)), v0),
    made(two, d, v, d1, u, us, ws, y, f, tw, ry, wd, K.p2.snd(Gc.And({d1 == d1 : S.Cpu}, Gc.And({u == u : Mm.Buffers}, {Nil{} == Nil{} : N.Halfs()})), Hp.Ex(Tr.Vs(), vs => Hp.Ex(Tr.Vs(), zs => Gc.And(Tr.From(two, vs, d), Gc.And(N.Bulk(two, vs, v, zs, u), S.Vars.cpu(zs, d1))))), tr)))

def near(+two: Nat, +most: U32, +n: Nat, +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +q: Qr.Rule, +hs: L.Hs(), +us: Tr.Vs(), +m: Mm.Buffers, +ts: Fw.Rs(), +gs: Fw.Grants(), +xs: Md.Bytes(), +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +ws: Tr.Vs(), +m2: Mm.Buffers, +tr: Tr.Step(Tr.Act.bulk{d1, u}, two, d, v, d1, u, Nil{}), +wd: Words(Me.Read(v, 3, F.Cpu.pc(d)), Me.Read(v, 3, U32.add(F.Cpu.pc(d), 1))), +tw: {Mk.Two(us) == two : Nat}, +same: Fw.Same(q, Md.Cfg.on{us, m, 1n, Rest(ts, gs, xs, x, qs)}, most), +mk: Yes(Mk.Cfg.mark(Md.Cfg.on{us, m, 1n, Rest(ts, gs, xs, x, qs)})), +eq: {Mk.Step(Md.Cfg.on{us, m, 1n, Rest(ts, gs, xs, x, qs)}, most) == Md.Cfg.on{Mk.Regs(us, ws), m2, 1n, Md.Rest{ts, gs, xs, Con{x, qs}}} : Md.Cfg}, +f: Tr.From(two, us, d), +v0: S.Control.is(v, 0, 0), +r1: S.Vars.has(us, Ma.Run(), 1), +l0: S.Vars.has(us, Ma.Left(), 0), +nx: S.Vars.has(us, Ma.Next(), Bool.pick(U32, waits, 0, 1)),
  +run: Fm.Runs(Own(us), m, ws, m2), +may: Yes(Mk.Touches.may(Fm.Touches(Own(us), m))), b: K.P2(Fn.Near(two, n, waits, hs, m, v), F.Pages.like(Md.Has.host(most), m, v))) -> K.P2(Fw.Same(q, Md.Cfg.on{us, m, 1n, Rest(ts, gs, xs, x, qs)}, most), K.P2(F.Bulk.both(two, most, Md.Cfg.on{us, m, 1n, Rest(ts, gs, xs, x, qs)}, d, v, d1, u), Fw.To.ready(two, most, n, False{}, hs, Md.Cfg.on{us, m, 1n, Rest(ts, gs, xs, x, qs)}, ts, gs, xs, Con{x, qs}, d1, u))):
  (+nr, +pg) = b
  gone(two, most, n, waits, d, v, d1, u, q, hs, us, m, ts, gs, xs, x, qs, ws, m2, tr, wd, tw, same, mk, eq, f, v0, r1, l0, nx, run, may, Fm.goes(Md.Has.host(most), two, n, waits, hs, m, v, Own(us), ws, m2, nr, pg, may, run))

def stepped(+two: Nat, +most: U32, +n: Nat, +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +q: Qr.Rule, +hs: L.Hs(), +us: Tr.Vs(), +m: Mm.Buffers, +ts: Fw.Rs(), +gs: Fw.Grants(), +xs: Md.Bytes(), +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +tr: Tr.Step(Tr.Act.bulk{d1, u}, two, d, v, d1, u, Nil{}), +wd: Words(Me.Read(v, 3, F.Cpu.pc(d)), Me.Read(v, 3, U32.add(F.Cpu.pc(d), 1))), +tw: {Mk.Two(us) == two : Nat}, +same: Fw.Same(q, Md.Cfg.on{us, m, 1n, Rest(ts, gs, xs, x, qs)}, most), +mk: Yes(Mk.Cfg.mark(Md.Cfg.on{us, m, 1n, Rest(ts, gs, xs, x, qs)})), +f: Tr.From(two, us, d), +s: L.Sim(Md.Has.host(most), two, n, waits, hs, m, v), +v0: S.Control.is(v, 0, 0), +r1: S.Vars.has(us, Ma.Run(), 1), +l0: S.Vars.has(us, Ma.Left(), 0), +nx: S.Vars.has(us, Ma.Next(), Bool.pick(U32, waits, 0, 1)), g: Made(q, us, m, 1n, Rest(ts, gs, xs, x, qs))) -> K.P2(Fw.Same(q, Md.Cfg.on{us, m, 1n, Rest(ts, gs, xs, x, qs)}, most), K.P2(F.Bulk.both(two, most, Md.Cfg.on{us, m, 1n, Rest(ts, gs, xs, x, qs)}, d, v, d1, u), Fw.To.ready(two, most, n, False{}, hs, Md.Cfg.on{us, m, 1n, Rest(ts, gs, xs, x, qs)}, ts, gs, xs, Con{x, qs}, d1, u))):
  (+ok, g1) = g
  (+ca, g2) = g1
  (+ws, g3) = g2
  (+m2, +run) = g3
  +e = {mark.is(us, m, 1n, Rest(ts, gs, xs, x, qs), ws, m2, ca, run) : {Mk.Mark(Md.Cfg.on{us, m, 1n, Rest(ts, gs, xs, x, qs)}) == Md.Cfg.on{Mk.Regs(us, ws), m2, 1n, Md.Rest{ts, gs, xs, Con{x, qs}}} : Md.Cfg}}
  near(two, most, n, waits, d, v, d1, u, q, hs, us, m, ts, gs, xs, x, qs, ws, m2, tr, wd, tw, same, mk, (%Equal.sym(Bool, Mk.Cfg.mark(Md.Cfg.on{us, m, 1n, Rest(ts, gs, xs, x, qs)}), True{}, mk) : {Bool.pick(Md.Cfg, _, Mk.Mark(Md.Cfg.on{us, m, 1n, Rest(ts, gs, xs, x, qs)}), Su.Step(Md.Cfg.on{us, m, 1n, Rest(ts, gs, xs, x, qs)}, most)) == Md.Cfg.on{Mk.Regs(us, ws), m2, 1n, Md.Rest{ts, gs, xs, Con{x, qs}}} : Md.Cfg}; e), f, v0, r1, l0, nx, run,
    touches.of(Qr.Rule.zo(q), us, m, 1n, Rest(ts, gs, xs, x, qs), Mk.Mark(Md.Cfg.on{us, m, 1n, Rest(ts, gs, xs, x, qs)}), Mk.Regs(us, ws), m2, 1n, Md.Rest{ts, gs, xs, Con{x, qs}}, e, ok), Ft.near.of(Md.Has.host(most), two, n, waits, hs, m, v, v0, s))

def ready(+two: Nat, +most: U32, +n: Nat, +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +q: Qr.Rule, +hs: L.Hs(), +us: Tr.Vs(), +m: Mm.Buffers, +ts: Fw.Rs(), +gs: Fw.Grants(), +xs: Md.Bytes(), +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +tr: Tr.Step(Tr.Act.bulk{d1, u}, two, d, v, d1, u, Nil{}), +a: Yes(Mk.At(v, F.Cpu.pc(d))), +fi: {U32.to_nat(Gr.U(two)) == two : Nat}, rd: Fw.Ready(two, most, n, waits, hs, us, m, d, v), +h: Good(Qr.Step(q, Md.Cfg.on{us, m, 1n, Rest(ts, gs, xs, x, qs)}, most))) -> K.P2(Fw.Same(q, Md.Cfg.on{us, m, 1n, Rest(ts, gs, xs, x, qs)}, most), K.P2(F.Bulk.both(two, most, Md.Cfg.on{us, m, 1n, Rest(ts, gs, xs, x, qs)}, d, v, d1, u), Fw.To.ready(two, most, n, False{}, hs, Md.Cfg.on{us, m, 1n, Rest(ts, gs, xs, x, qs)}, ts, gs, xs, Con{x, qs}, d1, u))):
  (+f, rd1) = rd
  (+s, rd2) = rd1
  (rd3, rd4) = rd2
  (+v0, +h1) = rd3
  (+left, +next) = rd4
  +mk = {chosen(us, m, Rest(ts, gs, xs, x, qs), F.Cpu.pc(d), h1, pc.of(us, d, K.p2.fst(S.Vars.cpu(us, d), S.Vars.has(us, Ma.Two(), Gr.U(two)), K.p2.snd(Gt.Full(us), K.P2(S.Vars.cpu(us, d), S.Vars.has(us, Ma.Two(), Gr.U(two))), f))), {==}, at.same(m, v, F.Cpu.pc(d), Ft.code.of(two, n, m, v, Fe.fixed.of(Md.Has.host(most), two, n, waits, hs, m, v, s)), a)) : Yes(Mk.Cfg.mark(Md.Cfg.on{us, m, 1n, Rest(ts, gs, xs, x, qs)}))}
  stepped(two, most, n, waits, d, v, d1, u, q, hs, us, m, ts, gs, xs, x, qs, tr, words(Me.Read(v, 3, F.Cpu.pc(d)), Me.Read(v, 3, U32.add(F.Cpu.pc(d), 1)), a), Fp.two.is(two, us, fi, Ft.from.two(two, us, d, f)), Fs.same(q, Md.Cfg.on{us, m, 1n, Rest(ts, gs, xs, x, qs)}, most, h), mk, f, s, v0, h1, left, next, steps(q, us, m, 1n, Rest(ts, gs, xs, x, qs), most, mk, h))

def bulk() -> Fw.Bulk.law():
  +two => +most => +n => +waits => +d => +v => +d1 => +u => e => +tr => +a => +q => +hs => +us => +m => +ts => +gs => +xs => +x => +qs => rd => +h =>
    ready(two, most, n, waits, d, v, d1, u, q, hs, us, m, ts, gs, xs, x, qs, tr, a, K.p2.fst({U32.to_nat(Gr.U(two)) == two : Nat}, K.P2({Md.Plain(most) == False{} : Bool}, {n == U32.to_nat(1073741824) : Nat}), e), rd, h)
