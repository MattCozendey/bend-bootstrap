import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/num.bend as Nm
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/sure.bend as Su
import ../../Machine/proofs/host/mark.bend as Mk
import ../../Machine/proofs/host/rule.bend as Qr
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_track.bend as Tr
import ./lanes_follow.bend as F
import ./lanes_like.bend as L
import ./lanes_like_rest.bend as Lr
import ./lanes_follow_way.bend as Fw
import ./lanes_follow_same.bend as Fs
import ./lanes_follow_end.bend as Fe
import ./lanes_follow_ask.bend as Fk
import ./lanes_follow_answer.bend as An
import ./lanes_follow_near.bend as Fn
import ./lanes_follow_blind.bend as Fb
import ./lanes_follow_host.bend as Fo
import ./lanes_follow_turn.bend as Fu
import ./lanes_follow_keeps.bend as Kp
import ./lanes_follow_late.bend as Lt
import ./lanes_follow_paged.bend as Pd
import ./lanes_follow_serves.bend as Se
import ./lanes_follow_status.bend as Ws
import ./lanes_follow_tail_cells.bend as Tc
import ./lanes_follow_tail_turn.bend as Td
import ./lanes_follow_tail_moves.bend as Mo
import ./lanes_follow_tail_first.bend as Tf
import ./lanes_follow_tail_push.bend as Pu
import ../../../../Shared/proofs/order.bend as Od
import ../../../../Shared/proofs/numop.bend as Q
import ./lanes_follow_grant.bend as Gt
import ./lanes_follow_hat.bend as Fh
import ./lanes_follow_tail.bend as Ta

# The steps behind the way, from the first one
# ============================================
#
# Tail.law of ./lanes_follow_way.bend. The inputs of the host and the pages of the first round are chosen from the lane alone. When the lane did not ask, they are those of v (run). When it asked for more arrays, or has no host, they are those of the answer (run). When it asked for more memory, the words that come are those of the model, which nobody knows before; but then the model and the lane get as many pages, so no later turn brings any (full).

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Off(b: Bool) -> Data:
  {b == False{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def plain(+two: Nat, +most: U32, +n: Nat, e: Fw.Env(two, most, n)) -> Off(Md.Plain(most)):
  (_, e1) = e
  (pl, _) = e1
  pl

def first.off(a: Bool, g: Bool, w: Bool, h: Off(a && (g || w))) -> Off(g && a):
  match a g w:
    case False{} True{} _:
      {==}
    case False{} False{} _:
      {==}
    case True{} True{} _:
      h
    case True{} False{} _:
      {==}

def paged.at(+host: Bool, +two: Nat, +v: Mm.Buffers, h: F.Paged(host, two, v)) -> F.Paged.at(host, v):
  (_, a) = h
  a

def from(+two: Nat, +most: U32, +n: Nat, +waits: Bool, +us: Fw.Vs(), +m: Mm.Buffers, +d: S.Cpu, +v: Mm.Buffers, h: Fw.Ready(two, most, n, waits, Nil{}, us, m, d, v)) -> Tr.From(two, F.Full(us, most), d):
  (f, _) = h
  Fu.full.from(Su.Short(us, most), two, us, d, f)

# The pages of v
def size.v(+v: Mm.Buffers, +u: Mm.Buffers, sm: F.Size.same(v, u, 1), h: F.Paged.at(True{}, v)) -> F.Pages(u, 1, Fb.Pv(v)):
  (h1, _) = h
  (+p, +a) = h1
  %Equal.sym(U32, Fb.Pv(v), p, Fb.pv(v, p, a)) : F.Pages(u, 1, _)
  Lr.pages.move(v, u, 1, p, a, sm)

# LEMMA: behind a first step with the cells
def first.inv(host: Bool, +gr: Bool, +two: Nat, +n: Nat, +d: S.Cpu, +m: Mm.Buffers, +v: Mm.Buffers, +m2: Mm.Buffers, +u: Mm.Buffers, +ec: Yes(Tf.Choice(gr, two, d, v)), st: Tc.Stay(m, v, m2, u), pg: F.Paged.at(host, v), +s: L.Sim(host, two, n, False{}, Nil{}, m2, u)) -> Lt.Inv(host, Fb.Pv(v), Tf.X(gr, two, d, v), False{}, m2, u):
  match host st pg s:
    case False{} _ _ _:
      Unit{}
    case True{} Tuple{Tuple{_, a2}, Tuple{_, b2}} pg +s:
      %Equal.sym(Bool, Tf.Choice(gr, two, d, v), True{}, ec) : Kp.Keeps(Fb.Pv(v), Kp.Cap(Fb.Pv(v), Tf.Mark(_, two, d, v)), False{}, m2, u)
      %Kp.control.same(v, u, Ws.big(True{}, two, n, False{}, Nil{}, m2, u, s), Equal.sym(Mu(), Me.Read(u, 0, 34), Me.Read(v, 0, 34), a2)) : Kp.Keeps(Fb.Pv(v), Kp.Cap(Fb.Pv(v), _), False{}, m2, u)
      Kp.first(Fb.Pv(v), m2, u, Lr.fixed.big(two, n, m2, u, Fe.fixed.of(True{}, two, n, False{}, Nil{}, m2, u, s)), size.v(v, u, b2, pg), Lt.sim.pages(two, n, Nil{}, m2, u, s))

# LEMMA: and before it, when the lane has stopped
def stop.inv(host: Bool, +two: Nat, +n: Nat, +m: Mm.Buffers, +v: Mm.Buffers, pg: F.Paged.at(host, v), +s: L.Sim(host, two, n, False{}, Nil{}, m, v)) -> Lt.Inv(host, Fb.Pv(v), Kp.Cap(Fb.Pv(v), Sv.Spirv.control(v, 34)), False{}, m, v):
  match host pg s:
    case False{} _ _:
      Unit{}
    case True{} pg +s:
      Kp.first(Fb.Pv(v), m, v, Lr.fixed.big(two, n, m, v, Fe.fixed.of(True{}, two, n, False{}, Nil{}, m, v, s)), size.v(v, v, {==}, pg), Lt.sim.pages(two, n, Nil{}, m, v, s))

def near(+gr: Bool, +two: Nat, +most: U32, +n: Nat, +h0: List<&2, Word(8n)>, +c: List<&2, Word(8n)>, +qs: Md.Bytes(), +e: Fw.Env(two, most, n), +waits: Bool, +us: Fw.Vs(), +m: Mm.Buffers, +d: S.Cpu, +v: Mm.Buffers, +rd: Fw.Ready(two, most, n, waits, Nil{}, us, m, d, v), +pg: F.Paged(Md.Has.host(most), two, v), +nb: Off(Tf.Choice(gr, two, d, v)), +ws: Fw.Vs(), +m2: Mm.Buffers, +ru: Fo.Rule(two, most, waits, F.Full(us, most), F.Sees(us, m, Ta.R(Fw.Later(Tf.Hand(two, d, v), gr), h0, Fb.Pv(v), Tf.X(gr, two, d, v), c, qs), most), ws, m2), +fit: Yes(Su.Turn.told(F.Full(us, most), m, F.Sees(us, m, Ta.R(Fw.Later(Tf.Hand(two, d, v), gr), h0, Fb.Pv(v), Tf.X(gr, two, d, v), c, qs), most), most))) -> Lt.Out(Md.Has.host(most), two, most, n, Nil{}, F.Full(us, most), F.Sees(us, m, Ta.R(Fw.Later(Tf.Hand(two, d, v), gr), h0, Fb.Pv(v), Tf.X(gr, two, d, v), c, qs), most), v, ws, m2, Fb.Pv(v), Tf.X(gr, two, d, v)):
  Tf.near(gr, two, most, n, waits, Nil{}, d, v, F.Full(us, most), m, Lt.Inputs(h0, Fb.Pv(v), Tf.X(gr, two, d, v)), c, qs, Ta.R(Fw.Later(Tf.Hand(two, d, v), gr), h0, Fb.Pv(v), Tf.X(gr, two, d, v), c, qs), {==}, plain(two, most, n, e), from(two, most, n, waits, us, m, d, v, rd), Ta.zero(two, most, n, waits, us, m, d, v, rd), nb, paged.at(Md.Has.host(most), two, v, pg), Fu.near.of(Md.Has.host(most), two, n, waits, Nil{}, m, v, Ta.zero(two, most, n, waits, us, m, d, v, rd), Ta.sim(two, most, n, waits, us, m, d, v, rd)), ws, m2, ru, fit)

# From a dispatch that goes on
# ----------------------------

def run.if(b: Bool, +two: Nat, +most: U32, +n: Nat, +q: Qr.Rule, +h0: List<&2, Word(8n)>, +c: List<&2, Word(8n)>, +qs: Md.Bytes(), +gr: Bool, +e: Fw.Env(two, most, n), +lg: Se.Long(h0), +p: Nat, +waits: Bool, +us: Fw.Vs(), +m: Mm.Buffers, +d: S.Cpu, +v: Mm.Buffers, +rd: Fw.Ready(two, most, n, waits, Nil{}, us, m, d, v), +pg: F.Paged(Md.Has.host(most), two, v), +h: Fs.Good(Qr.Steps(q, 1n+p, Ta.On(us, m, 1n, Fw.Later(Tf.Hand(two, d, v), gr), h0, Fb.Pv(v), Tf.X(gr, two, d, v), c, qs), most)), +ec: {Tf.Choice(gr, two, d, v) == b : Bool}) -> Fw.Tail(gr, two, most, 1n+p, waits, Ta.On(us, m, 1n, Fw.Later(Tf.Hand(two, d, v), gr), h0, Fb.Pv(v), Tf.X(gr, two, d, v), c, qs), d, v):
  match b ec:
    case True{} +ec:
      Ta.mark.of(two, most, n, q, h0, Fb.Pv(v), Tf.X(gr, two, d, v), c, qs, gr, p, Fw.Later(Tf.Hand(two, d, v), gr), waits, us, m, d, v, rd, pg, h, {==}, +m2 => +u => st => +s => first.inv(Md.Has.host(most), gr, two, n, d, m, v, m2, u, ec, st, paged.at(Md.Has.host(most), two, v, pg), s),
        +us2 => +m2 => +d1 => +u => r => j => g => o => Ta.go(p, True{}, two, most, n, q, h0, Fb.Pv(v), Tf.X(gr, two, d, v), c, qs, lg, Kp.cap.le(Fb.Pv(v), Tf.Mark(Tf.Choice(gr, two, d, v), two, d, v)), e, plain(two, most, n, e))(False{})(us2)(m2)(d1)(u)(r)(j)(g)(o),
        Tc.cells(two, most, n, waits, Nil{}, d, v, q, us, m, Ta.R(Fw.Later(Tf.Hand(two, d, v), gr), h0, Fb.Pv(v), Tf.X(gr, two, d, v), c, qs), e, rd, Tf.mark.to(two, most, n, waits, Nil{}, d, v, us, m, Ta.R(Fw.Later(Tf.Hand(two, d, v), gr), h0, Fb.Pv(v), Tf.X(gr, two, d, v), c, qs), e, rd, ec), Fw.good.head(q, p, Ta.On(us, m, 1n, Fw.Later(Tf.Hand(two, d, v), gr), h0, Fb.Pv(v), Tf.X(gr, two, d, v), c, qs), most, h)))
    case False{} +ec:
      Ta.turn.of(two, most, n, q, h0, Fb.Pv(v), Tf.X(gr, two, d, v), c, qs, gr, p, Fw.Later(Tf.Hand(two, d, v), gr), waits, us, m, d, v, rd, pg, h, first.off(Mk.At(v, F.Cpu.pc(d)), gr, Bool.not(Mk.Whole(v, two)), ec),
        +us2 => +m2 => +d1 => +u => r => j => g => o => Ta.go(p, False{}, two, most, n, q, h0, Fb.Pv(v), Tf.X(gr, two, d, v), c, qs, lg, Kp.cap.le(Fb.Pv(v), Tf.Mark(Tf.Choice(gr, two, d, v), two, d, v)), e, plain(two, most, n, e))(Fw.Later(Tf.Hand(two, d, v), gr))({==})({==})(us2)(m2)(d1)(u)(r)(j)(g)(o),
        Td.any(two, most, n, waits, Nil{}, d, v, q, us, m, Ta.R(Fw.Later(Tf.Hand(two, d, v), gr), h0, Fb.Pv(v), Tf.X(gr, two, d, v), c, qs), Fb.Pv(v), Tf.X(gr, two, d, v), {==}, e, rd, Tf.mark.off(two, most, n, waits, Nil{}, d, v, us, m, Ta.R(Fw.Later(Tf.Hand(two, d, v), gr), h0, Fb.Pv(v), Tf.X(gr, two, d, v), c, qs), e, rd, ec), Fw.good.head(q, p, Ta.On(us, m, 1n, Fw.Later(Tf.Hand(two, d, v), gr), h0, Fb.Pv(v), Tf.X(gr, two, d, v), c, qs), most, h),
          +ws => +m2 => +ru => +fit => +my => near(gr, two, most, n, h0, c, qs, e, waits, us, m, d, v, rd, pg, ec, ws, m2, ru, fit)))

def run(i: Nat, +two: Nat, +most: U32, +n: Nat, +q: Qr.Rule, +h0: List<&2, Word(8n)>, +c: List<&2, Word(8n)>, +qs: Md.Bytes(), +gr: Bool, +e: Fw.Env(two, most, n), +lg: Se.Long(h0), +waits: Bool, +us: Fw.Vs(), +m: Mm.Buffers, +d: S.Cpu, +v: Mm.Buffers, +rd: Fw.Ready(two, most, n, waits, Nil{}, us, m, d, v), +pg: F.Paged(Md.Has.host(most), two, v), h: Fs.Good(Qr.Steps(q, i, Ta.On(us, m, 1n, Fw.Later(Tf.Hand(two, d, v), gr), h0, Fb.Pv(v), Tf.X(gr, two, d, v), c, qs), most))) -> Fw.Tail(gr, two, most, i, waits, Ta.On(us, m, 1n, Fw.Later(Tf.Hand(two, d, v), gr), h0, Fb.Pv(v), Tf.X(gr, two, d, v), c, qs), d, v):
  match i h:
    case 0n _:
      Pu.stay(gr, two, most, 0n, waits, Ta.On(us, m, 1n, Fw.Later(Tf.Hand(two, d, v), gr), h0, Fb.Pv(v), Tf.X(gr, two, d, v), c, qs), d, v, Fw.ready.meets(two, most, n, waits, Nil{}, us, m, d, v, 1n, Ta.R(Fw.Later(Tf.Hand(two, d, v), gr), h0, Fb.Pv(v), Tf.X(gr, two, d, v), c, qs), rd), Inl{{==}})
    case 1n++p +h:
      run.if(Tf.Choice(gr, two, d, v), two, most, n, q, h0, c, qs, gr, e, lg, p, waits, us, m, d, v, rd, pg, h, {==})

# No page comes any more
# ----------------------
def Enough(+m: Mm.Buffers, +q0: U32) -> Data:
  Sigma<&2, &2, U32, k => K.P2(F.Pages(m, 1, k), Yes(U32.is_le(q0, k)))>

def goal.le(a: Bool, +q0: U32, +x: U32, +k: U32, +lx: Yes(U32.is_le(x, q0)), +l: Yes(U32.is_le(q0, k))) -> Yes(U32.is_le(Lt.Goal(a, q0, x), k)):
  match a:
    case True{}:
      l
    case False{}:
      Od.le.trans(x, q0, k, lx, l)

def gift.zero(+a: Bool, +m: Mm.Buffers, +h0: List<&2, Word(8n)>, +q0: U32, +x: U32, +c: List<&2, Word(8n)>, +qs: Md.Bytes(), +lx: Yes(U32.is_le(x, q0)), h: Enough(m, q0)) -> {Su.Gift(m, a, Lt.Rest(h0, q0, x, c, qs)) == 0n : Nat}:
  (+k, h1) = h
  (pk, l) = h1
  %Equal.sym(Nat, Su.Goal(a, Lt.Rest(h0, q0, x, c, qs)), U32.to_nat(Lt.Goal(a, q0, x)), Lt.goal(a, h0, q0, x, c, qs)) : {Nat.sub(_, Su.Pages.of(Mm.Buffers.at(m, 1))) == 0n : Nat}
  %Equal.sym(Nat, Su.Pages.of(Mm.Buffers.at(m, 1)), U32.to_nat(k), Lt.pages.nat(m, k, Gt.there(m, 1, k, pk))) : {Nat.sub(U32.to_nat(Lt.Goal(a, q0, x)), _) == 0n : Nat}
  Lt.sub.none(U32.to_nat(Lt.Goal(a, q0, x)), U32.to_nat(k), Q.le.nat(Lt.Goal(a, q0, x), k, goal.le(a, q0, x, k, lx, l)))

def gift.same(+a: Bool, +gr: Bool, +m: Mm.Buffers, +h0: List<&2, Word(8n)>, +q0: U32, +x: U32, +c: List<&2, Word(8n)>, +qs: Md.Bytes(), +lx: Yes(U32.is_le(x, q0)), h: Enough(m, q0)) -> {Su.Gift(m, a, Lt.Rest(h0, q0, x, c, qs)) == Su.Gift(m, a, Ta.R(Fw.Later(Fh.Half(0), gr), h0, q0, x, c, qs)) : Nat}:
  Equal.trans(Nat, Su.Gift(m, a, Lt.Rest(h0, q0, x, c, qs)), 0n, Su.Gift(m, a, Ta.R(Fw.Later(Fh.Half(0), gr), h0, q0, x, c, qs)), gift.zero(a, m, h0, q0, x, c, qs, lx, h), Equal.sym(Nat, Su.Gift(m, a, Ta.R(Fw.Later(Fh.Half(0), gr), h0, q0, x, c, qs)), 0n, Lt.sub.none(0n, Su.Pages.of(Mm.Buffers.at(m, 1)), Kp.le.zero(Su.Pages.of(Mm.Buffers.at(m, 1))))))

def sees.same(+us: Fw.Vs(), +gr: Bool, +most: U32, +m: Mm.Buffers, +h0: List<&2, Word(8n)>, +q0: U32, +x: U32, +c: List<&2, Word(8n)>, +qs: Md.Bytes(), +lx: Yes(U32.is_le(x, q0)), h: Enough(m, q0)) -> {Su.Turn.sees(us, m, Lt.Rest(h0, q0, x, c, qs), most) == Su.Turn.sees(us, m, Ta.R(Fw.Later(Fh.Half(0), gr), h0, q0, x, c, qs), most) : Mm.Buffers}:
  Equal.cong(Nat, Mm.Buffers, g => Bool.pick(Mm.Buffers, Su.Looks(us, m) && Md.Gives(most), Su.Given(m, g, most), m), Su.Gift(m, Su.Blind(us, m), Lt.Rest(h0, q0, x, c, qs)), Su.Gift(m, Su.Blind(us, m), Ta.R(Fw.Later(Fh.Half(0), gr), h0, q0, x, c, qs)), gift.same(Su.Blind(us, m), gr, m, h0, q0, x, c, qs, lx, h))

def late(+gr: Bool, +two: Nat, +most: U32, +n: Nat, +h0: List<&2, Word(8n)>, +q0: U32, +x: U32, +c: List<&2, Word(8n)>, +qs: Md.Bytes(), +lx: Yes(U32.is_le(x, q0)), +e: Fw.Env(two, most, n), +waits: Bool, +us: Fw.Vs(), +m: Mm.Buffers, +d: S.Cpu, +v: Mm.Buffers, +rd: Fw.Ready(two, most, n, waits, Nil{}, us, m, d, v), +en: Enough(m, q0), +i: Lt.Inv(Md.Has.host(most), q0, x, waits, m, v), +ws: Fw.Vs(), +m2: Mm.Buffers, +ru: Fo.Rule(two, most, waits, F.Full(us, most), F.Sees(us, m, Ta.R(Fw.Later(Fh.Half(0), gr), h0, q0, x, c, qs), most), ws, m2), +fit: Yes(Su.Turn.told(F.Full(us, most), m, F.Sees(us, m, Ta.R(Fw.Later(Fh.Half(0), gr), h0, q0, x, c, qs), most), most)), +my: Kp.May(waits, F.Full(us, most), F.Sees(us, m, Ta.R(Fw.Later(Fh.Half(0), gr), h0, q0, x, c, qs), most)), np: K.P2(Fn.Near(two, n, waits, Nil{}, m, v), F.Pages.like(Md.Has.host(most), m, v))) -> Lt.Out(Md.Has.host(most), two, most, n, Nil{}, F.Full(us, most), F.Sees(us, m, Ta.R(Fw.Later(Fh.Half(0), gr), h0, q0, x, c, qs), most), v, ws, m2, q0, x):
  (+bn, +pk) = np
  Lt.late(two, most, n, waits, Nil{}, F.Full(us, most), m, F.Sees(us, m, Ta.R(Fw.Later(Fh.Half(0), gr), h0, q0, x, c, qs), most), v, ws, m2, q0, x, h0, c, qs, lx, plain(two, most, n, e), sees.same(F.Full(us, most), gr, most, m, h0, q0, x, c, qs, lx, en), bn, Ta.zero(two, most, n, waits, us, m, d, v, rd), pk, ru, my, fit, i)

def full.if(b: Bool, +two: Nat, +most: U32, +n: Nat, +q: Qr.Rule, +h0: List<&2, Word(8n)>, +c: List<&2, Word(8n)>, +qs: Md.Bytes(), +gr: Bool, +e: Fw.Env(two, most, n), +lg: Se.Long(h0), +p: Nat, +waits: Bool, +us: Fw.Vs(), +m: Mm.Buffers, +d: S.Cpu, +v: Mm.Buffers, +w: Mm.Buffers, +en: Enough(m, Fb.Pv(v)), +iv: Lt.Inv(Md.Has.host(most), Fb.Pv(v), Kp.Cap(Fb.Pv(v), Sv.Spirv.control(v, 34)), waits, m, w), +rd: Fw.Ready(two, most, n, waits, Nil{}, us, m, d, w), +pg: F.Paged(Md.Has.host(most), two, w), +h: Fs.Good(Qr.Steps(q, 1n+p, Ta.On(us, m, 1n, Fw.Later(Fh.Half(0), gr), h0, Fb.Pv(v), Kp.Cap(Fb.Pv(v), Sv.Spirv.control(v, 34)), c, qs), most)), +ec: {Tf.Choice(gr, two, d, w) == b : Bool}) -> Fw.Tail(gr, two, most, 1n+p, waits, Ta.On(us, m, 1n, Fw.Later(Fh.Half(0), gr), h0, Fb.Pv(v), Kp.Cap(Fb.Pv(v), Sv.Spirv.control(v, 34)), c, qs), d, w):
  match b ec:
    case True{} +ec:
      Ta.mark.of(two, most, n, q, h0, Fb.Pv(v), Kp.Cap(Fb.Pv(v), Sv.Spirv.control(v, 34)), c, qs, gr, p, Fw.Later(Fh.Half(0), gr), waits, us, m, d, w, rd, pg, h, {==}, +m2 => +u => st => +s => Ta.stay(two, most, n, Fb.Pv(v), Kp.Cap(Fb.Pv(v), Sv.Spirv.control(v, 34)), waits, m, w, m2, u, Ta.big(two, most, n, waits, m, w, Ta.sim(two, most, n, waits, us, m, d, w, rd)), Ta.zero(two, most, n, waits, us, m, d, w, rd), iv, st),
        +us2 => +m2 => +d1 => +u => r => j => g => o => Ta.go(p, True{}, two, most, n, q, h0, Fb.Pv(v), Kp.Cap(Fb.Pv(v), Sv.Spirv.control(v, 34)), c, qs, lg, Kp.cap.le(Fb.Pv(v), Sv.Spirv.control(v, 34)), e, plain(two, most, n, e))(False{})(us2)(m2)(d1)(u)(r)(j)(g)(o),
        Tc.cells(two, most, n, waits, Nil{}, d, w, q, us, m, Ta.R(Fw.Later(Fh.Half(0), gr), h0, Fb.Pv(v), Kp.Cap(Fb.Pv(v), Sv.Spirv.control(v, 34)), c, qs), e, rd, Tf.mark.to(two, most, n, waits, Nil{}, d, w, us, m, Ta.R(Fw.Later(Fh.Half(0), gr), h0, Fb.Pv(v), Kp.Cap(Fb.Pv(v), Sv.Spirv.control(v, 34)), c, qs), e, rd, ec), Fw.good.head(q, p, Ta.On(us, m, 1n, Fw.Later(Fh.Half(0), gr), h0, Fb.Pv(v), Kp.Cap(Fb.Pv(v), Sv.Spirv.control(v, 34)), c, qs), most, h)))
    case False{} +ec:
      Ta.turn.of(two, most, n, q, h0, Fb.Pv(v), Kp.Cap(Fb.Pv(v), Sv.Spirv.control(v, 34)), c, qs, gr, p, Fw.Later(Fh.Half(0), gr), waits, us, m, d, w, rd, pg, h, first.off(Mk.At(w, F.Cpu.pc(d)), gr, Bool.not(Mk.Whole(w, two)), ec),
        +us2 => +m2 => +d1 => +u => r => j => g => o => Ta.go(p, False{}, two, most, n, q, h0, Fb.Pv(v), Kp.Cap(Fb.Pv(v), Sv.Spirv.control(v, 34)), c, qs, lg, Kp.cap.le(Fb.Pv(v), Sv.Spirv.control(v, 34)), e, plain(two, most, n, e))(Fw.Later(Fh.Half(0), gr))({==})({==})(us2)(m2)(d1)(u)(r)(j)(g)(o),
        Td.any(two, most, n, waits, Nil{}, d, w, q, us, m, Ta.R(Fw.Later(Fh.Half(0), gr), h0, Fb.Pv(v), Kp.Cap(Fb.Pv(v), Sv.Spirv.control(v, 34)), c, qs), Fb.Pv(v), Kp.Cap(Fb.Pv(v), Sv.Spirv.control(v, 34)), {==}, e, rd, Tf.mark.off(two, most, n, waits, Nil{}, d, w, us, m, Ta.R(Fw.Later(Fh.Half(0), gr), h0, Fb.Pv(v), Kp.Cap(Fb.Pv(v), Sv.Spirv.control(v, 34)), c, qs), e, rd, ec), Fw.good.head(q, p, Ta.On(us, m, 1n, Fw.Later(Fh.Half(0), gr), h0, Fb.Pv(v), Kp.Cap(Fb.Pv(v), Sv.Spirv.control(v, 34)), c, qs), most, h),
          +ws => +m2 => +ru => +fit => +my => late(gr, two, most, n, h0, Fb.Pv(v), Kp.Cap(Fb.Pv(v), Sv.Spirv.control(v, 34)), c, qs, Kp.cap.le(Fb.Pv(v), Sv.Spirv.control(v, 34)), e, waits, us, m, d, w, rd, en, iv, ws, m2, ru, fit, my, Fu.near.of(Md.Has.host(most), two, n, waits, Nil{}, m, w, Ta.zero(two, most, n, waits, us, m, d, w, rd), Ta.sim(two, most, n, waits, us, m, d, w, rd)))))

def full(i: Nat, +two: Nat, +most: U32, +n: Nat, +q: Qr.Rule, +h0: List<&2, Word(8n)>, +c: List<&2, Word(8n)>, +qs: Md.Bytes(), +gr: Bool, +e: Fw.Env(two, most, n), +lg: Se.Long(h0), +waits: Bool, +us: Fw.Vs(), +m: Mm.Buffers, +d: S.Cpu, +v: Mm.Buffers, +w: Mm.Buffers, +en: Enough(m, Fb.Pv(v)), +iv: Lt.Inv(Md.Has.host(most), Fb.Pv(v), Kp.Cap(Fb.Pv(v), Sv.Spirv.control(v, 34)), waits, m, w), +rd: Fw.Ready(two, most, n, waits, Nil{}, us, m, d, w), +pg: F.Paged(Md.Has.host(most), two, w), h: Fs.Good(Qr.Steps(q, i, Ta.On(us, m, 1n, Fw.Later(Fh.Half(0), gr), h0, Fb.Pv(v), Kp.Cap(Fb.Pv(v), Sv.Spirv.control(v, 34)), c, qs), most))) -> Fw.Tail(gr, two, most, i, waits, Ta.On(us, m, 1n, Fw.Later(Fh.Half(0), gr), h0, Fb.Pv(v), Kp.Cap(Fb.Pv(v), Sv.Spirv.control(v, 34)), c, qs), d, w):
  match i h:
    case 0n _:
      Pu.stay(gr, two, most, 0n, waits, Ta.On(us, m, 1n, Fw.Later(Fh.Half(0), gr), h0, Fb.Pv(v), Kp.Cap(Fb.Pv(v), Sv.Spirv.control(v, 34)), c, qs), d, w, Fw.ready.meets(two, most, n, waits, Nil{}, us, m, d, w, 1n, Ta.R(Fw.Later(Fh.Half(0), gr), h0, Fb.Pv(v), Kp.Cap(Fb.Pv(v), Sv.Spirv.control(v, 34)), c, qs), rd), Inl{{==}})
    case 1n++p +h:
      full.if(Tf.Choice(gr, two, d, w), two, most, n, q, h0, c, qs, gr, e, lg, p, waits, us, m, d, v, w, en, iv, rd, pg, h, {==})

# The pages of the answer
# -----------------------
def enough.eq(+b: U32, +v: Mm.Buffers, +z: Mm.Buffers, +w: Mm.Buffers, +p: U32, +q1: U32, +k: U32, +v3: S.Control.is(v, 3, 1), +vb: S.Control.is(v, 3, b), pv: F.Pages(v, b, p), pw: F.Pages(w, b, q1), me: An.Memory(v, w, p, q1), +zk: F.Pages(z, 1, k), +wk: F.Pages(w, 1, k)) -> Enough(z, Fb.Pv(v)):
  match me:
    case Inr{Tuple{t, _}}:
      Mo.three(Enough(z, Fb.Pv(v)), v, v3, t)
    case Inl{Tuple{_, l}}:
      +e = {K.some.inj(U32, b, 1, Equal.trans(Mu(), Some{b}, Me.Read(v, 0, 3), Some{1}, Equal.sym(Mu(), Me.Read(v, 0, 3), Some{b}, vb), v3)) : {b == 1 : U32}}
      (k, (zk, (%Equal.sym(U32, Fb.Pv(v), p, Fb.pv(v, p, (%e : F.Pages(v, _, p); pv))) : Yes(U32.is_le(_, k)); (%Lr.pages.same(w, 1, q1, k, (%e : F.Pages(w, _, q1); pw), wk) : Yes(U32.is_le(p, _)); l))))

# LEMMA: the model has all that the lane had before, and what came
def enough(+most: U32, +m: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +z: Mm.Buffers, +hh: {Md.Has.host(most) == True{} : Bool}, +v3: S.Control.is(v, 3, 1), nu: Gc.Alt({Md.Has.host(most) == False{} : Bool}, An.Nums(most, v, w)), pd: Fk.Paid(most, m, v, w, z)) -> Enough(z, Fb.Pv(v)):
  match nu pd:
    case Inl{e} _:
      K.ft(Enough(z, Fb.Pv(v)), Equal.trans(Bool, True{}, Md.Has.host(most), False{}, Equal.sym(Bool, Md.Has.host(most), True{}, hh), e))
    case Inr{_} Inl{e}:
      K.ft(Enough(z, Fb.Pv(v)), Equal.trans(Bool, True{}, Md.Has.host(most), False{}, Equal.sym(Bool, Md.Has.host(most), True{}, hh), e))
    case Inr{Tuple{+b, Tuple{+y, Tuple{+p, Tuple{+q1, Tuple{Tuple{_, Tuple{vb, _}}, Tuple{Tuple{pv, pw}, Tuple{_, Tuple{_, me}}}}}}}}} Inr{Inl{Tuple{_, Tuple{+k, Tuple{Tuple{zk, wk}, _}}}}}:
      enough.eq(b, v, z, w, p, q1, k, v3, vb, pv, pw, me, zk, wk)
    case Inr{_} Inr{Inr{Tuple{t, _}}}:
      Mo.three(Enough(z, Fb.Pv(v)), v, v3, t)

def nums.of(+two: Nat, +most: U32, +v: Mm.Buffers, +w: Mm.Buffers, g: An.Good(two, most, v, w)) -> Gc.Alt({Md.Has.host(most) == False{} : Bool}, An.Nums(most, v, w)):
  (_, a) = g
  (_, b) = a
  b

# What the lane asks for
# ----------------------
def Size.of(a: Maybe<&2, U32>) -> Bool:
  match a:
    case Some{+k}:
      U32.is_lt(127, k)
    case None{}:
      False{}

def Want(+v: Mm.Buffers) -> Bool:
  Size.of(W.Size(v, 0)) && (U32.is_eq(Sv.Spirv.control(v, 0), 4) && (U32.is_eq(Sv.Spirv.control(v, 3), 1) || U32.is_eq(Sv.Spirv.control(v, 3), 2)))

def big.of(a: Maybe<&2, U32>, +v: Mm.Buffers, +e: {W.Size(v, 0) == a : Mu()}, h: Yes(Size.of(a))) -> Lo.Big(v):
  match a h:
    case Some{+k} h:
      (k, (e, h))
    case None{} h:
      K.ff(Lo.Big(v), h)

def word.is(+v: Mm.Buffers, +bv: Lo.Big(v), +i: U32, +k: U32, +l: Yes(U32.is_lt(i, 127)), h: Yes(U32.is_eq(Sv.Spirv.control(v, i), k))) -> S.Control.is(v, i, k):
  %Q.eq.of(Sv.Spirv.control(v, i), k, h) : S.Control.is(v, i, _)
  Fb.told(v, i, bv, l)

def three.is(a: Bool, +v: Mm.Buffers, +bv: Lo.Big(v), +ea: {U32.is_eq(Sv.Spirv.control(v, 3), 1) == a : Bool}, h: Yes(a || U32.is_eq(Sv.Spirv.control(v, 3), 2))) -> Gc.Alt(S.Control.is(v, 3, 1), S.Control.is(v, 3, 2)):
  match a ea h:
    case True{} ea _:
      Inl{word.is(v, bv, 3, 1, {==}, ea)}
    case False{} _ h:
      Inr{word.is(v, bv, 3, 2, {==}, h)}

def want.is(+v: Mm.Buffers, +h: Yes(Want(v))) -> K.P2(Lo.Big(v), Ws.Pages(v)):
  +r = U32.is_eq(Sv.Spirv.control(v, 3), 1) || U32.is_eq(Sv.Spirv.control(v, 3), 2)
  +bv = {big.of(W.Size(v, 0), v, {==}, K.and.l(Size.of(W.Size(v, 0)), U32.is_eq(Sv.Spirv.control(v, 0), 4) && r, h)) : Lo.Big(v)}
  +h2 = {K.and.r(Size.of(W.Size(v, 0)), U32.is_eq(Sv.Spirv.control(v, 0), 4) && r, h) : Yes(U32.is_eq(Sv.Spirv.control(v, 0), 4) && r)}
  (bv, (word.is(v, bv, 0, 4, {==}, K.and.l(U32.is_eq(Sv.Spirv.control(v, 0), 4), r, h2)), three.is(U32.is_eq(Sv.Spirv.control(v, 3), 1), v, bv, {==}, K.and.r(U32.is_eq(Sv.Spirv.control(v, 0), 4), r, h2))))

def or.of(+v: Mm.Buffers, h: Gc.Alt(S.Control.is(v, 3, 1), S.Control.is(v, 3, 2))) -> Yes(U32.is_eq(Sv.Spirv.control(v, 3), 1) || U32.is_eq(Sv.Spirv.control(v, 3), 2)):
  match h:
    case Inl{e}:
      %Equal.sym(U32, Sv.Spirv.control(v, 3), 1, Lo.control(v, 3, 1, e)) : Yes(U32.is_eq(_, 1) || U32.is_eq(_, 2))
      {==}
    case Inr{e}:
      %Equal.sym(U32, Sv.Spirv.control(v, 3), 2, Lo.control(v, 3, 2, e)) : Yes(U32.is_eq(_, 1) || U32.is_eq(_, 2))
      {==}

def want.of(+v: Mm.Buffers, b: Lo.Big(v), h: Ws.Pages(v)) -> Yes(Want(v)):
  (+k, b1) = b
  (e, l) = b1
  (v0, v3) = h
  %Equal.sym(Mu(), W.Size(v, 0), Some{k}, e) : Yes(Size.of(_) && (U32.is_eq(Sv.Spirv.control(v, 0), 4) && (U32.is_eq(Sv.Spirv.control(v, 3), 1) || U32.is_eq(Sv.Spirv.control(v, 3), 2))))
  %Equal.sym(Bool, U32.is_lt(127, k), True{}, l) : Yes(_ && (U32.is_eq(Sv.Spirv.control(v, 0), 4) && (U32.is_eq(Sv.Spirv.control(v, 3), 1) || U32.is_eq(Sv.Spirv.control(v, 3), 2))))
  %Equal.sym(U32, Sv.Spirv.control(v, 0), 4, Lo.control(v, 0, 4, v0)) : Yes(U32.is_eq(_, 4) && (U32.is_eq(Sv.Spirv.control(v, 3), 1) || U32.is_eq(Sv.Spirv.control(v, 3), 2)))
  or.of(v, v3)

# From a dispatch that is over
# ----------------------------
def calm.if(+two: Nat, +most: U32, +n: Nat, +q: Qr.Rule, +h0: List<&2, Word(8n)>, +c: List<&2, Word(8n)>, +qs: Md.Bytes(), +gr: Bool, +e: Fw.Env(two, most, n), +lg: Se.Long(h0), +p: Nat, +us: Fw.Vs(), +m: Mm.Buffers, +d: S.Cpu, +v: Mm.Buffers, +g: Word(16n), +b: Bool, +no: Off(Want(v)), +st: Fw.Stopped(two, most, n, Nil{}, us, m, d, v), +pg: F.Paged(Md.Has.host(most), two, v), +h: Fs.Good(Qr.Steps(q, 1n+p, Ta.On(us, m, 0n, Con{Fw.Rd(g, b), Fw.Later(Tf.Hand(two, d, v), gr)}, h0, Fb.Pv(v), Tf.X(gr, two, d, v), c, qs), most)), w: Ws.What(v, Ta.On(us, m, 0n, Con{Fw.Rd(g, b), Fw.Later(Tf.Hand(two, d, v), gr)}, h0, Fb.Pv(v), Tf.X(gr, two, d, v), c, qs), most)) -> Fw.Tail(gr, two, most, 1n+p, False{}, Ta.On(us, m, 0n, Con{Fw.Rd(g, b), Fw.Later(Tf.Hand(two, d, v), gr)}, h0, Fb.Pv(v), Tf.X(gr, two, d, v), c, qs), d, v):
  match w:
    case Inl{+v0}:
      Ta.end.of(two, most, n, q, h0, Fb.Pv(v), Tf.X(gr, two, d, v), c, qs, gr, p, Con{Fw.Rd(g, b), Fw.Later(Tf.Hand(two, d, v), gr)}, us, m, d, v, st, h, +us2 => +m2 => r => _ => o => run(p, two, most, n, q, h0, c, qs, gr, e, lg, False{}, us2, m2, d, v, r, pg, o),
        Fe.stopped(q, two, most, n, Nil{}, us, d, m, v, Con{Fw.Rd(g, b), Fw.Later(Tf.Hand(two, d, v), gr)}, {==}, Nil{}, Lt.Inputs(h0, Fb.Pv(v), Tf.X(gr, two, d, v)), Con{c, qs}, e, v0, st, Fw.good.head(q, p, Ta.On(us, m, 0n, Con{Fw.Rd(g, b), Fw.Later(Tf.Hand(two, d, v), gr)}, h0, Fb.Pv(v), Tf.X(gr, two, d, v), c, qs), most, h)))
    case Inr{Inl{pa}}:
      K.ft(Fw.Tail(gr, two, most, 1n+p, False{}, Ta.On(us, m, 0n, Con{Fw.Rd(g, b), Fw.Later(Tf.Hand(two, d, v), gr)}, h0, Fb.Pv(v), Tf.X(gr, two, d, v), c, qs), d, v), Equal.trans(Bool, True{}, Want(v), False{}, Equal.sym(Bool, Want(v), True{}, want.of(v, Ws.big(Md.Has.host(most), two, n, False{}, Nil{}, m, v, Ta.sim0(two, most, n, us, m, d, v, st)), pa)), no))
    case Inr{Inr{l}}:
      Ta.last(two, most, gr, p, Ta.On(us, m, 0n, Con{Fw.Rd(g, b), Fw.Later(Tf.Hand(two, d, v), gr)}, h0, Fb.Pv(v), Tf.X(gr, two, d, v), c, qs), d, v, Fw.stopped.meets(two, most, n, Nil{}, us, m, d, v, 0n, Ta.R(Con{Fw.Rd(g, b), Fw.Later(Tf.Hand(two, d, v), gr)}, h0, Fb.Pv(v), Tf.X(gr, two, d, v), c, qs), st), l)

# no question of the lane
def calm(i: Nat, +two: Nat, +most: U32, +n: Nat, +q: Qr.Rule, +h0: List<&2, Word(8n)>, +c: List<&2, Word(8n)>, +qs: Md.Bytes(), +gr: Bool, +e: Fw.Env(two, most, n), +lg: Se.Long(h0), +us: Fw.Vs(), +m: Mm.Buffers, +d: S.Cpu, +v: Mm.Buffers, +g: Word(16n), +b: Bool, +no: Off(Want(v)), +st: Fw.Stopped(two, most, n, Nil{}, us, m, d, v), +pg: F.Paged(Md.Has.host(most), two, v), h: Fs.Good(Qr.Steps(q, i, Ta.On(us, m, 0n, Con{Fw.Rd(g, b), Fw.Later(Tf.Hand(two, d, v), gr)}, h0, Fb.Pv(v), Tf.X(gr, two, d, v), c, qs), most))) -> Fw.Tail(gr, two, most, i, False{}, Ta.On(us, m, 0n, Con{Fw.Rd(g, b), Fw.Later(Tf.Hand(two, d, v), gr)}, h0, Fb.Pv(v), Tf.X(gr, two, d, v), c, qs), d, v):
  match i h:
    case 0n _:
      Pu.stay(gr, two, most, 0n, False{}, Ta.On(us, m, 0n, Con{Fw.Rd(g, b), Fw.Later(Tf.Hand(two, d, v), gr)}, h0, Fb.Pv(v), Tf.X(gr, two, d, v), c, qs), d, v, Fw.stopped.meets(two, most, n, Nil{}, us, m, d, v, 0n, Ta.R(Con{Fw.Rd(g, b), Fw.Later(Tf.Hand(two, d, v), gr)}, h0, Fb.Pv(v), Tf.X(gr, two, d, v), c, qs), st), Inl{{==}})
    case 1n++p +h:
      calm.if(two, most, n, q, h0, c, qs, gr, e, lg, p, us, m, d, v, g, b, no, st, pg, h, Ws.which(q, two, most, n, Nil{}, us, d, m, v, Con{Fw.Rd(g, b), Fw.Later(Tf.Hand(two, d, v), gr)}, Nil{}, h0, Con{Lt.Bytes.of(U32.to_nat(Fb.Pv(v))), Lt.Rows.of(U32.to_nat(Tf.X(gr, two, d, v)))}, Con{c, qs}, lg, st, Fw.good.head(q, p, Ta.On(us, m, 0n, Con{Fw.Rd(g, b), Fw.Later(Tf.Hand(two, d, v), gr)}, h0, Fb.Pv(v), Tf.X(gr, two, d, v), c, qs), most, h)))

# an answer that leaves the memory
def same(i: Nat, +two: Nat, +most: U32, +n: Nat, +q: Qr.Rule, +h0: List<&2, Word(8n)>, +c: List<&2, Word(8n)>, +qs: Md.Bytes(), +gr: Bool, +e: Fw.Env(two, most, n), +lg: Se.Long(h0), +us: Fw.Vs(), +m: Mm.Buffers, +d: S.Cpu, +v: Mm.Buffers, +g: Word(16n), +b: Bool, +v0: S.Control.is(v, 0, 4), +w: Mm.Buffers, +ga: An.Good(two, most, v, w), +e1: {Mm.Buffers.at(w, 1) == Mm.Buffers.at(v, 1) : Maybe<&2, Mm.Buffer>}, +st: Fw.Stopped(two, most, n, Nil{}, us, m, d, v), +pg: F.Paged(Md.Has.host(most), two, v), h: Fs.Good(Qr.Steps(q, i, Ta.On(us, m, 0n, Con{Fw.Rd(g, b), Fw.Later(Tf.Hand(two, d, w), gr)}, h0, Fb.Pv(w), Tf.X(gr, two, d, w), c, qs), most))) -> Fw.Tail(gr, two, most, i, False{}, Ta.On(us, m, 0n, Con{Fw.Rd(g, b), Fw.Later(Tf.Hand(two, d, w), gr)}, h0, Fb.Pv(w), Tf.X(gr, two, d, w), c, qs), d, v):
  match i h:
    case 0n _:
      Pu.stay(gr, two, most, 0n, False{}, Ta.On(us, m, 0n, Con{Fw.Rd(g, b), Fw.Later(Tf.Hand(two, d, w), gr)}, h0, Fb.Pv(w), Tf.X(gr, two, d, w), c, qs), d, v, Fw.stopped.meets(two, most, n, Nil{}, us, m, d, v, 0n, Ta.R(Con{Fw.Rd(g, b), Fw.Later(Tf.Hand(two, d, w), gr)}, h0, Fb.Pv(w), Tf.X(gr, two, d, w), c, qs), st), Inl{{==}})
    case 1n++p +h:
      Ta.ask.of(two, most, n, q, h0, Fb.Pv(w), Tf.X(gr, two, d, w), c, qs, gr, gr, p, Con{Fw.Rd(g, b), Fw.Later(Tf.Hand(two, d, w), gr)}, {==}, us, m, d, v, w, e, st, v0, ga, An.sim.same(Md.Has.host(most), two, n, False{}, m, v, w, e1, Ta.sim0(two, most, n, us, m, d, v, st)), h, +us2 => +m2 => +r => _ => o => run(p, two, most, n, q, h0, c, qs, gr, e, lg, True{}, us2, m2, d, w, r, Ta.paged.w(two, most, v, w, pg, ga), o))

def more.in(+two: Nat, +most: U32, +n: Nat, +q: Qr.Rule, +h0: List<&2, Word(8n)>, +c: List<&2, Word(8n)>, +qs: Md.Bytes(), +gr: Bool, +e: Fw.Env(two, most, n), +lg: Se.Long(h0), +p: Nat, +us: Fw.Vs(), +m: Mm.Buffers, +d: S.Cpu, +v: Mm.Buffers, +g: Word(16n), +b: Bool, +hh: {Md.Has.host(most) == True{} : Bool}, +v0: S.Control.is(v, 0, 4), +v3: S.Control.is(v, 3, 1), +st: Fw.Stopped(two, most, n, Nil{}, us, m, d, v), +pg: F.Paged(Md.Has.host(most), two, v), +h: Fs.Good(Qr.Steps(q, 1n+p, Ta.On(us, m, 0n, Con{Fw.Rd(g, b), Fw.Later(Fh.Half(0), gr)}, h0, Fb.Pv(v), Kp.Cap(Fb.Pv(v), Sv.Spirv.control(v, 34)), c, qs), most)), a: Ta.Given(two, most, n, m, v)) -> Fw.Tail(gr, two, most, 1n+p, False{}, Ta.On(us, m, 0n, Con{Fw.Rd(g, b), Fw.Later(Fh.Half(0), gr)}, h0, Fb.Pv(v), Kp.Cap(Fb.Pv(v), Sv.Spirv.control(v, 34)), c, qs), d, v):
  (+w, a1) = a
  (+ga, sw) = a1
  +s0 = {Ta.sim0(two, most, n, us, m, d, v, st) : L.Sim(Md.Has.host(most), two, n, False{}, Nil{}, m, v)}
  Ta.ask.of(two, most, n, q, h0, Fb.Pv(v), Kp.Cap(Fb.Pv(v), Sv.Spirv.control(v, 34)), c, qs, gr, gr, p, Con{Fw.Rd(g, b), Fw.Later(Fh.Half(0), gr)}, {==}, us, m, d, v, w, e, st, v0, ga, sw, h, +us2 => +m2 => +r => +pd => o => full(p, two, most, n, q, h0, c, qs, gr, e, lg, True{}, us2, m2, d, v, w, enough(most, m, v, w, m2, hh, v3, nums.of(two, most, v, w, ga), pd),
    Ta.paid.of(two, most, n, Fb.Pv(v), Kp.Cap(Fb.Pv(v), Sv.Spirv.control(v, 34)), us2, m, m2, d, v, w, Ta.big(two, most, n, False{}, m, v, s0), r, ga, pd, stop.inv(Md.Has.host(most), two, n, m, v, paged.at(Md.Has.host(most), two, v, pg), s0)), r, Ta.paged.w(two, most, v, w, pg, ga), o))

# an answer with more memory
def more(i: Nat, +two: Nat, +most: U32, +n: Nat, +q: Qr.Rule, +h0: List<&2, Word(8n)>, +c: List<&2, Word(8n)>, +qs: Md.Bytes(), +gr: Bool, +e: Fw.Env(two, most, n), +lg: Se.Long(h0), +us: Fw.Vs(), +m: Mm.Buffers, +d: S.Cpu, +v: Mm.Buffers, +g: Word(16n), +b: Bool, +hh: {Md.Has.host(most) == True{} : Bool}, +v0: S.Control.is(v, 0, 4), +v3: S.Control.is(v, 3, 1), +st: Fw.Stopped(two, most, n, Nil{}, us, m, d, v), +pg: F.Paged(Md.Has.host(most), two, v), h: Fs.Good(Qr.Steps(q, i, Ta.On(us, m, 0n, Con{Fw.Rd(g, b), Fw.Later(Fh.Half(0), gr)}, h0, Fb.Pv(v), Kp.Cap(Fb.Pv(v), Sv.Spirv.control(v, 34)), c, qs), most))) -> Fw.Tail(gr, two, most, i, False{}, Ta.On(us, m, 0n, Con{Fw.Rd(g, b), Fw.Later(Fh.Half(0), gr)}, h0, Fb.Pv(v), Kp.Cap(Fb.Pv(v), Sv.Spirv.control(v, 34)), c, qs), d, v):
  match i h:
    case 0n _:
      Pu.stay(gr, two, most, 0n, False{}, Ta.On(us, m, 0n, Con{Fw.Rd(g, b), Fw.Later(Fh.Half(0), gr)}, h0, Fb.Pv(v), Kp.Cap(Fb.Pv(v), Sv.Spirv.control(v, 34)), c, qs), d, v, Fw.stopped.meets(two, most, n, Nil{}, us, m, d, v, 0n, Ta.R(Con{Fw.Rd(g, b), Fw.Later(Fh.Half(0), gr)}, h0, Fb.Pv(v), Kp.Cap(Fb.Pv(v), Sv.Spirv.control(v, 34)), c, qs), st), Inl{{==}})
    case 1n++p +h:
      more.in(two, most, n, q, h0, c, qs, gr, e, lg, p, us, m, d, v, g, b, hh, v0, v3, st, pg, h, Ta.given(two, most, n, m, v, e, pg, Ta.sim0(two, most, n, us, m, d, v, st), (v0, Inl{v3})))

# The choice
# ----------
def at.calm(+gr: Bool, +two: Nat, +most: U32, +n: Nat, +h0: List<&2, Word(8n)>, +d: S.Cpu, +v: Mm.Buffers, +e: Fw.Env(two, most, n), +lg: Se.Long(h0), +pg: F.Paged(Md.Has.host(most), two, v), +no: Off(Want(v))) -> Fw.Tail.at(gr, two, most, n, d, v):
  (Tf.Hand(two, d, v), (Lt.Inputs(h0, Fb.Pv(v), Tf.X(gr, two, d, v)), +q => +i => +us => +m => +c => +qs => (+waits => +rd => h => run(i, two, most, n, q, h0, c, qs, gr, e, lg, waits, us, m, d, v, rd, pg, h), +g => +b => +st => h => calm(i, two, most, n, q, h0, c, qs, gr, e, lg, us, m, d, v, g, b, no, st, pg, h))))

def at.same(+gr: Bool, +two: Nat, +most: U32, +n: Nat, +h0: List<&2, Word(8n)>, +d: S.Cpu, +v: Mm.Buffers, +e: Fw.Env(two, most, n), +lg: Se.Long(h0), +pg: F.Paged(Md.Has.host(most), two, v), +v0: S.Control.is(v, 0, 4), a: An.There(two, most, v)) -> Fw.Tail.at(gr, two, most, n, d, v):
  (+w, a1) = a
  (+ga, +e1) = a1
  (Tf.Hand(two, d, w), (Lt.Inputs(h0, Fb.Pv(w), Tf.X(gr, two, d, w)), +q => +i => +us => +m => +c => +qs => (+waits => +rd => _ => Lr.not.four(Fw.Tail(gr, two, most, i, waits, Ta.On(us, m, 1n, Fw.Later(Tf.Hand(two, d, w), gr), h0, Fb.Pv(w), Tf.X(gr, two, d, w), c, qs), d, v), v, Ta.zero(two, most, n, waits, us, m, d, v, rd), v0), +g => +b => +st => h => same(i, two, most, n, q, h0, c, qs, gr, e, lg, us, m, d, v, g, b, v0, w, ga, e1, st, pg, h))))

def at.more(+gr: Bool, +two: Nat, +most: U32, +n: Nat, +h0: List<&2, Word(8n)>, +d: S.Cpu, +v: Mm.Buffers, +e: Fw.Env(two, most, n), +lg: Se.Long(h0), +pg: F.Paged(Md.Has.host(most), two, v), +hh: {Md.Has.host(most) == True{} : Bool}, +v0: S.Control.is(v, 0, 4), +v3: S.Control.is(v, 3, 1)) -> Fw.Tail.at(gr, two, most, n, d, v):
  (Fh.Half(0), (Lt.Inputs(h0, Fb.Pv(v), Kp.Cap(Fb.Pv(v), Sv.Spirv.control(v, 34))), +q => +i => +us => +m => +c => +qs => (+waits => +rd => _ => Lr.not.four(Fw.Tail(gr, two, most, i, waits, Ta.On(us, m, 1n, Fw.Later(Fh.Half(0), gr), h0, Fb.Pv(v), Kp.Cap(Fb.Pv(v), Sv.Spirv.control(v, 34)), c, qs), d, v), v, Ta.zero(two, most, n, waits, us, m, d, v, rd), v0), +g => +b => +st => h => more(i, two, most, n, q, h0, c, qs, gr, e, lg, us, m, d, v, g, b, hh, v0, v3, st, pg, h))))

def at.host(host: Bool, +gr: Bool, +two: Nat, +most: U32, +n: Nat, +h0: List<&2, Word(8n)>, +d: S.Cpu, +v: Mm.Buffers, +e: Fw.Env(two, most, n), +lg: Se.Long(h0), +pg: F.Paged(Md.Has.host(most), two, v), +hh: {Md.Has.host(most) == host : Bool}, +gv: {Md.Gives(most) == host : Bool}, +bv: Lo.Big(v), +v0: S.Control.is(v, 0, 4), v3: Gc.Alt(S.Control.is(v, 3, 1), S.Control.is(v, 3, 2)), +f: {Nm.fits(Nu.n32(), Sl.Slice.size(two)) == True{} : Bool}, pa: F.Paged.at(host, v)) -> Fw.Tail.at(gr, two, most, n, d, v):
  match host hh gv v3 pa:
    case False{} +hh +gv _ pa:
      at.same(gr, two, most, n, h0, d, v, e, lg, pg, v0, An.answer(False{}, two, most, v, Sv.Spirv.control(v, 4), hh, gv, bv, v0, Inl{{==}}, Fb.told(v, 4, bv, {==}), f, pa))
    case True{} +hh +gv Inr{v3} pa:
      at.same(gr, two, most, n, h0, d, v, e, lg, pg, v0, An.answer(True{}, two, most, v, Sv.Spirv.control(v, 4), hh, gv, bv, v0, Inr{v3}, Fb.told(v, 4, bv, {==}), f, pa))
    case True{} +hh +gv Inl{+v3} _:
      at.more(gr, two, most, n, h0, d, v, e, lg, pg, hh, v0, v3)

def at.ask(+gr: Bool, +two: Nat, +most: U32, +n: Nat, +h0: List<&2, Word(8n)>, +d: S.Cpu, +v: Mm.Buffers, +e: Fw.Env(two, most, n), +lg: Se.Long(h0), +pg: F.Paged(Md.Has.host(most), two, v), f: {Nm.fits(Nu.n32(), Sl.Slice.size(two)) == True{} : Bool}, w: K.P2(Lo.Big(v), Ws.Pages(v))) -> Fw.Tail.at(gr, two, most, n, d, v):
  (+bv, pa) = w
  (+v0, v3) = pa
  at.host(Md.Has.host(most), gr, two, most, n, h0, d, v, e, lg, pg, {==}, Equal.sym(Bool, Md.Has.host(most), Md.Gives(most), Fk.gives(most, plain(two, most, n, e))), bv, v0, v3, f, paged.at(Md.Has.host(most), two, v, pg))

def at.if(b: Bool, +gr: Bool, +two: Nat, +most: U32, +n: Nat, +h0: List<&2, Word(8n)>, +d: S.Cpu, +v: Mm.Buffers, +e: Fw.Env(two, most, n), +lg: Se.Long(h0), +pg: F.Paged(Md.Has.host(most), two, v), +ew: {Want(v) == b : Bool}) -> Fw.Tail.at(gr, two, most, n, d, v):
  match b ew:
    case False{} ew:
      at.calm(gr, two, most, n, h0, d, v, e, lg, pg, ew)
    case True{} ew:
      at.ask(gr, two, most, n, h0, d, v, e, lg, pg, K.p2.fst({Nm.fits(Nu.n32(), Sl.Slice.size(two)) == True{} : Bool}, F.Paged.at(Md.Has.host(most), v), pg), want.is(v, ew))

# LEMMA
def tail() -> Fw.Tail.law():
  +gr => +two => +most => +n => +d => +v => e => pg => at.if(Want(v), gr, two, most, n, Se.Much(), d, v, e, Se.much(), pg, {==})
