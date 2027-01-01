# One turn of the model on a way of the lane
# ==========================================
#
# For ./lanes_hops_walk.bend. The model is at us with m and has turns left, and a run goes on behind the way (Heeds of ./lanes_follow.bend). When its step keeps the rule q, and gives a place with one turn less, then it is no step with the cells, and the
# turn of the lane is so as Both of ./lanes_hops.bend says (facts). It is a turn inside the function (inside), or the jump of the hop (jump).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/tail.bend as Kn
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/host/awake.bend as Aw
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/live.bend as Li
import ../../Machine/proofs/may_loose.bend as Ls
import ../../Machine/proofs/may_memory.bend as Mz
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/mark.bend as Mk
import ../../Machine/proofs/host/kept.bend as Kt
import ../../Machine/proofs/host/rule.bend as Qr
import ../../Machine/proofs/host/more.bend as Mo
import ../../Machine/proofs/host/sure.bend as Su
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/ins.bend as I
import ../../Link/proofs/ruled_ins.bend as Iq
import ../../Link/proofs/ruled_ins_step.bend as Isq
import ../../Link/proofs/ruled_ins_turns.bend as Itq
import ../../Link/proofs/rel.bend as Lr
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_track.bend as Tr
import ./lanes_follow.bend as F
import ./lanes_follow_keeps.bend as Kp
import ./lanes_follow_turn.bend as Fu
import ./lanes_follow_tail_turn.bend as Tt
import ./lanes_follow_swells.bend as Sw
import ../../Machine/proofs/group_turn.bend as Gt
import ./lanes_hops.bend as Ho
import ./lanes_hops_more.bend as Hm
import ./lanes_hops_sees.bend as Hs

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Off(b: Bool) -> Data:
  {b == False{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

# The step is a turn
# ------------------

# c, when it goes on, has n turns left
def Left(+n: Nat, c: Md.Cfg) -> Data:
  match c:
    case Md.Cfg.on{_, _, +b, _}:
      {b == n : Nat}
    case _:
      Unit

def left.mark(ok: Bool, e: R.End(), +us: Tr.Vs(), +b: Nat, +r: Md.Rest) -> Left(b, Su.Turn.if(ok, Mk.Ends(e, us, b, r))):
  match ok e:
    case False{} _:
      Unit{}
    case True{} None{}:
      Unit{}
    case True{} Some{Me.St{_, _}}:
      {==}

def left.no(n: Nat, -G: Type, e: {n == 1n+n : Nat}) -> G:
  match n:
    case 0n:
      K.zero.succ(G, 0n, e)
    case 1n+(+p):
      left.no(p, G, K.succ.inj(p, 1n+p, e))

def no.mark.of(s: Bool, +ws: Tr.Vs(), +m2: Mm.Buffers, +b: Nat, +r: Md.Rest, -G: Type, h: Left(1n+b, Su.Shut(s, Md.Cfg.on{ws, m2, b, r}))) -> G:
  match s:
    case True{}:
      left.no(b, G, h)
    case False{}:
      left.no(b, G, h)

# a step with the cells takes no turn
def no.mark(k: Bool, +us: Tr.Vs(), +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, +ws: Tr.Vs(), +m2: Mm.Buffers, +r2: Md.Rest, e: {Bool.pick(Md.Cfg, k, Mk.Mark(Md.Cfg.on{us, m, 1n+b, r}), Su.Step(Md.Cfg.on{us, m, 1n+b, r}, most)) == Su.Shut(Su.Short(us, most), Md.Cfg.on{ws, m2, b, r2}) : Md.Cfg}) -> Off(k):
  match k:
    case False{}:
      {==}
    case True{}:
      no.mark.of(Su.Short(us, most), ws, m2, b, r2, Off(True{}), (%e : Left(1n+b, _); left.mark(Mk.Calm(Me.Read(m, 0, 0)), Mk.Turn(us, m), us, 1n+b, Mk.Taken(r))))

def one(+us: Tr.Vs(), +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, +h1: S.Vars.has(us, Ma.Run(), 1)) -> {Su.Step(Md.Cfg.on{us, m, b, r}, most) == Su.Turns.on(Su.Short(us, most), F.Full(us, most), m, b, r, most) : Md.Cfg}:
  %Equal.sym(Mu(), Me.At(U32, us, 0, 0), Some{1}, h1) : {Su.Step.on(_, us, m, b, r, most) == Su.Turns.on(Su.Short(us, most), F.Full(us, most), m, b, r, most) : Md.Cfg}
  {==}

def On(c: Md.Cfg) -> Data:
  match c:
    case Md.Cfg.on{_, _, _, _}:
      Unit
    case _:
      Empty

def shut.on(s: Bool, +ws: Tr.Vs(), +m2: Mm.Buffers, +b: Nat, +r: Md.Rest) -> On(Su.Shut(s, Md.Cfg.on{ws, m2, b, r})):
  match s:
    case True{}:
      Unit{}
    case False{}:
      Unit{}

def fits.if(ok: Bool, s: Bool, +c: Md.Cfg, h: On(Su.Shut(s, Su.Turn.if(ok, c)))) -> Yes(ok):
  match ok s:
    case True{} _:
      {==}
    case False{} True{}:
      Empty.absurd(Yes(False{}), h)
    case False{} False{}:
      Empty.absurd(Yes(False{}), h)

def fits(+us: Tr.Vs(), +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, +ws: Tr.Vs(), +m2: Mm.Buffers, +r2: Md.Rest, +h1: S.Vars.has(us, Ma.Run(), 1), +e: {Su.Step(Md.Cfg.on{us, m, 1n+b, r}, most) == Su.Shut(Su.Short(us, most), Md.Cfg.on{ws, m2, b, r2}) : Md.Cfg}) -> Yes(Fu.Fits(F.Full(us, most), m, F.Sees(us, m, r, most), r, most)):
  fits.if(Fu.Fits(F.Full(us, most), m, F.Sees(us, m, r, most), r, most), Su.Short(us, most), Md.Turn(1n+b, F.Full(us, most), F.Sees(us, m, r, most), r),
    (%one(us, m, 1n+b, r, most, h1) : On(_); (%Equal.sym(Md.Cfg, Su.Step(Md.Cfg.on{us, m, 1n+b, r}, most), Su.Shut(Su.Short(us, most), Md.Cfg.on{ws, m2, b, r2}), e) : On(_); shut.on(Su.Short(us, most), ws, m2, b, r2))))

# What the rule says of it
# ------------------------

# the turn from us0 with the buffers z of the model. waits: an answer of the host waits. v: the lane
def Facts(+q: Qr.Rule, +waits: Bool, +us0: Tr.Vs(), +z: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Ho.Ruled(Qr.Rule.zo(q), us0, z), Yes(Qr.Hop.may(q, us0, z))), Gc.And(Kp.May(waits, us0, z), Yes(Ls.Touches.may(Su.Turn.two(us0), F.Turn.touches(us0, v)))))

def zones(+q: Qr.Rule, +us: Tr.Vs(), +m: Mm.Buffers, +r: Md.Rest, +most: U32, +d: Md.Cfg, +h1: S.Vars.has(us, Ma.Run(), 1), h: Yes(Qr.Guard(q, Md.Cfg.on{us, m, 1n, r}, d, most))) -> Yes(Mz.Touches.may(Qr.Rule.zo(q), F.Turn.touches(F.Full(us, most), F.Sees(us, m, r, most)))):
  +vs = F.Full(us, most)
  +z = F.Sees(us, m, r, most)
  K.and.l(Mz.Touches.may(Qr.Rule.zo(q), F.Turn.touches(vs, z)), Qr.Hop.may(q, vs, z), K.and.r(Mk.Sure.of(z, Mk.Two.of(vs), Me.At(U32, vs, Ma.Pc(), 0)), Qr.Mem.may(q, vs, z), K.and.l(Mk.Sure.of(z, Mk.Two.of(vs), Me.At(U32, vs, Ma.Pc(), 0)) && Qr.Mem.may(q, vs, z), Qr.Owns(vs, z), Fu.guard.both(q, us, m, r, most, d, h1, h))))

def facts.at(+q: Qr.Rule, +waits: Bool, +us: Tr.Vs(), +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, +ws: Tr.Vs(), +m2: Mm.Buffers, +r2: Md.Rest, +v: Mm.Buffers, +h1: S.Vars.has(us, Ma.Run(), 1), +nx: S.Vars.has(us, Ma.Next(), Bool.pick(U32, waits, 0, 1)), +er: Off(Su.is.none(Md.Rest.reqs(r))), +te: {F.Turn.touches(F.Full(us, most), v) == F.Turn.touches(F.Full(us, most), F.Sees(us, m, r, most)) : T.Touches()},
  +mk: Off(Mk.Cfg.mark(Md.Cfg.on{us, m, 1n+b, r})), +e: {Mk.Step(Md.Cfg.on{us, m, 1n+b, r}, most) == Su.Shut(Su.Short(us, most), Md.Cfg.on{ws, m2, b, r2}) : Md.Cfg}, +k: Yes(Kt.Step.kept(q, Md.Cfg.on{us, m, 1n+b, r}, most))) -> Facts(q, waits, F.Full(us, most), F.Sees(us, m, r, most), v):
  +d = Su.Step(Md.Cfg.on{us, m, 1n+b, r}, most)
  +vs = F.Full(us, most)
  +z = F.Sees(us, m, r, most)
  +es = {(%mk : {Bool.pick(Md.Cfg, _, Mk.Mark(Md.Cfg.on{us, m, 1n+b, r}), d) == Su.Shut(Su.Short(us, most), Md.Cfg.on{ws, m2, b, r2}) : Md.Cfg}; e) : {d == Su.Shut(Su.Short(us, most), Md.Cfg.on{ws, m2, b, r2}) : Md.Cfg}}
  +g = {(%mk : Yes(Bool.pick(Bool, _, Mk.Mark.may(Qr.Rule.zo(q), Md.Cfg.on{us, m, 1n+b, r}, Mk.Mark(Md.Cfg.on{us, m, 1n+b, r})), Qr.Guard(q, Md.Cfg.on{us, m, 1n+b, r}, d, most))); k) : Yes(Qr.Guard(q, Md.Cfg.on{us, m, 1n, r}, d, most))}
  (((zones(q, us, m, r, most, d, h1, g), Fu.guard.owns(q, us, m, r, most, d, h1, g)), Fu.guard.hops(q, us, m, r, most, d, h1, g)),
    (Tt.writes(waits, vs, z, r, er, Fu.full.next(Su.Short(us, most), us, Bool.pick(U32, waits, 0, 1), nx), K.and.r(Su.Turn.fits(vs, m, z, most), Su.Turn.may(vs, z, r), fits(us, m, b, r, most, ws, m2, r2, h1, es)), Fu.guard.counts(q, us, m, r, most, d, h1, g)),
      (%Equal.sym(T.Touches(), F.Turn.touches(vs, v), F.Turn.touches(vs, z), te) : Yes(Ls.Touches.may(Su.Turn.two(vs), _)); Fu.guard.own(q, us, m, r, most, d, h1, g))))

# LEMMA
def facts(+q: Qr.Rule, +waits: Bool, +us: Tr.Vs(), +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, +ws: Tr.Vs(), +m2: Mm.Buffers, +r2: Md.Rest, +v: Mm.Buffers, +h1: S.Vars.has(us, Ma.Run(), 1), +nx: S.Vars.has(us, Ma.Next(), Bool.pick(U32, waits, 0, 1)), +er: Off(Su.is.none(Md.Rest.reqs(r))), +te: {F.Turn.touches(F.Full(us, most), v) == F.Turn.touches(F.Full(us, most), F.Sees(us, m, r, most)) : T.Touches()},
  +e: {Mk.Step(Md.Cfg.on{us, m, 1n+b, r}, most) == Su.Shut(Su.Short(us, most), Md.Cfg.on{ws, m2, b, r2}) : Md.Cfg}, +k: Yes(Kt.Step.kept(q, Md.Cfg.on{us, m, 1n+b, r}, most))) -> Facts(q, waits, F.Full(us, most), F.Sees(us, m, r, most), v):
  facts.at(q, waits, us, m, b, r, most, ws, m2, r2, v, h1, nx, er, te, no.mark(Mk.Cfg.mark(Md.Cfg.on{us, m, 1n+b, r}), us, m, b, r, most, ws, m2, r2, e), e, k)

# Turns left
# ----------

def is.long(vs: Tr.Vs()) -> Bool:
  match vs:
    case Con{_, Con{_, _}}:
      True{}
    case _:
      False{}

def too.short(-G: Type, +vs: Tr.Vs(), h: {is.long(vs) == False{} : Bool}, e: {vs == Gt.First() : Tr.Vs()}) -> G:
  K.ft(G, (%e : {is.long(_) == False{} : Bool}; h))

def not.zero(+l: U32, e: {U32.is_eq(l, 0) == False{} : Bool}) -> Yes(U32.is_ne(l, 0)):
  %Equal.sym(Bool, U32.is_eq(l, 0), False{}, e) : {Bool.not(_) == True{} : Bool}
  {==}

def alive.if(short: Bool, us: Tr.Vs(), h1: S.Vars.has(us, Ma.Run(), 1), e: {U32.is_eq(Su.Var(us, Ma.Left()), 0) == short : Bool}, f: Gt.Full(Su.Full(short, us))) -> Ho.Alive(Su.Full(short, us)):
  match short us h1 e f:
    case _ Nil{} h0 _ _:
      K.none.some(U32, Ho.Alive(Su.Full(short, Nil{})), 1, h0)
    case True{} Con{+a, Nil{}} _ _ f0:
      too.short(Ho.Alive([a]), Gt.Shape([a]), {==}, f0)
    case False{} Con{+a, Nil{}} _ _ f0:
      too.short(Ho.Alive([a]), Gt.Shape([a]), {==}, f0)
    case True{} Con{_, Con{_, _}} h0 _ _:
      (h0, (1, ({==}, {==})))
    case False{} Con{_, Con{+l, _}} h0 e0 _:
      (h0, (l, ({==}, not.zero(l, e0))))

def shared(+most: U32, h: {Md.Plain(most) == False{} : Bool}) -> {Md.Shared(most) == True{} : Bool}:
  %Equal.sym(Bool, Md.Plain(most), False{}, h) : {Bool.not(_) == True{} : Bool}
  {==}

# LEMMA
def alive(+us: Tr.Vs(), +most: U32, +two: Nat, +d: S.Cpu, +ep: {Md.Plain(most) == False{} : Bool}, +h1: S.Vars.has(us, Ma.Run(), 1), f: Tr.From(two, F.Full(us, most), d)) -> Ho.Alive(F.Full(us, most)):
  (+g, _) = f
  alive.if(Su.Short(us, most), us, h1, (%Equal.sym(Bool, Md.Shared(most), True{}, shared(most, ep)) : {U32.is_eq(Su.Var(us, Ma.Left()), 0) == (_ && U32.is_eq(Su.Var(us, Ma.Left()), 0)) : Bool}; {==}), g)

# The two kinds of turns
# ----------------------

def both(+q: Qr.Rule, +nr: Ck.Rule, +ak: Mo.Asks, +ez: {Qr.Rule.zo(q) == nr : Ck.Rule}, +waits: Bool, +two: Nat, +us: Tr.Vs(), +m: Mm.Buffers, +r: Md.Rest, +most: U32, +ws: Tr.Vs(), +m2: Mm.Buffers, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +f: Gc.And(Tr.From(two, F.Full(us, most), d), S.Vars.cpu(ws, d1)), +tz: N.Turned(two, F.Full(us, most), F.Sees(us, m, r, most), ws, m2), +tv: N.Turned(two, F.Full(us, most), v, ws, u), +te: {F.Turn.touches(F.Full(us, most), v) == F.Turn.touches(F.Full(us, most), F.Sees(us, m, r, most)) : T.Touches()},
  +al: Ho.Alive(F.Full(us, most)), +mo: Yes(Mo.Turn.more(ak, F.Full(us, most), F.Sees(us, m, r, most))), +mv: Yes(Mo.Turn.more(ak, F.Full(us, most), v)), h: Facts(q, waits, F.Full(us, most), F.Sees(us, m, r, most), v)) -> Ho.Both(nr, ak, two, F.Full(us, most), F.Sees(us, m, r, most), ws, d, v, d1, u):
  ((+ru, _), _) = h
  (f, (((m2, tz), tv), ((te, (%ez : Ho.Ruled(_, F.Full(us, most), F.Sees(us, m, r, most)); ru)), (al, (mo, mv)))))

# LEMMA
def inside(+nr: Ck.Rule, +ak: Mo.Asks, +waits: Bool, +two: Nat, +us: Tr.Vs(), +m: Mm.Buffers, +r: Md.Rest, +most: U32, +ws: Tr.Vs(), +m2: Mm.Buffers, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +f: Gc.And(Tr.From(two, F.Full(us, most), d), S.Vars.cpu(ws, d1)), +tz: N.Turned(two, F.Full(us, most), F.Sees(us, m, r, most), ws, m2), +tv: N.Turned(two, F.Full(us, most), v, ws, u), +te: {F.Turn.touches(F.Full(us, most), v) == F.Turn.touches(F.Full(us, most), F.Sees(us, m, r, most)) : T.Touches()},
  +al: Ho.Alive(F.Full(us, most)), +mo: Hm.Turn.more(True{}, ak, F.Full(us, most), F.Sees(us, m, r, most)), +mv: Yes(Mo.Turn.more(ak, F.Full(us, most), v)), +h: Facts(Iq.Host(nr), waits, F.Full(us, most), F.Sees(us, m, r, most), v)) -> Ho.Inside(nr, ak, two, d, v, d1, u):
  (+m1, +st) = mo
  ((_, +hp), _) = h
  (F.Full(us, most), (F.Sees(us, m, r, most), (ws, (both(Iq.Host(nr), nr, ak, {==}, waits, two, us, m, r, most, ws, m2, d, v, d1, u, f, tz, tv, te, al, m1, mv, h), (hp, st)))))

# The jump of a hop
# -----------------

def Jumps.at(how: Isq.How, +n: Lr.Nums, +two: U32, +zo: Ck.Rule, +fp: U32, c: Md.Cfg) -> Data:
  match c:
    case Md.Cfg.on{+us, +m, _, _}:
      Hp.Ex(U32, pc => Gc.And(Gc.And(S.Vars.has(us, Ma.Pc(), pc), S.Vars.has(us, Ma.Fp(), fp)), Isq.How.ins(how, n, two, zo, m, pc, fp)))
    case _:
      Unit

def live(+how: Isq.How, +n: Lr.Nums, +two: U32, +zo: Ck.Rule, +m: Mm.Buffers, +left: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two2: U32, +acc: U32, +b: Nat, +r: Md.Rest, o: Li.Other, i: Isq.How.ins(how, n, two, zo, m, pc, fp)) -> Jumps.at(how, n, two, zo, fp, Md.Cfg.on{Li.Vars(Kn.Kept{1, left, pc, fp, alt, sp, two2, acc, m}, o), m, b, r}):
  match o:
    case Li.Other{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      (pc, (({==}, {==}), i))

def jumps.at(+how: Isq.How, +n: Lr.Nums, +two: U32, +zo: Ck.Rule, +c: Md.Cfg, +m: Mm.Buffers, +left: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two2: U32, +acc: U32, +b: Nat, +r: Md.Rest, h: Aw.Up(c, m, left, pc, fp, alt, sp, two2, acc, b, r), i: Isq.How.ins(how, n, two, zo, m, pc, fp)) -> Jumps.at(how, n, two, zo, fp, c):
  ((+o, e), _) = h
  %Equal.sym(Md.Cfg, c, Md.Cfg.on{Li.Vars(Kn.Kept{1, left, pc, fp, alt, sp, two2, acc, m}, o), m, b, r}, e) : Jumps.at(how, n, two, zo, fp, _)
  live(how, n, two, zo, m, left, pc, fp, alt, sp, two2, acc, b, r, o, i)

def jumps.is(+how: Isq.How, +nr: Ck.Rule, +ev: I.Env, +c: Md.Cfg, h: Itq.Ins.at(how, nr, ev, c)) -> Hp.Ex(U32, fp => Jumps.at(how, I.Env.n(ev), I.Env.two(ev), nr, fp, c)):
  (+bank, (+m, (+pc, (+left, (+b, (+r, (u, i))))))) = h
  (U32.from_nat(Fr.Fp(1n, I.Env.top(ev), bank)), jumps.at(how, I.Env.n(ev), I.Env.two(ev), nr, c, m, left, pc, U32.from_nat(Fr.Fp(1n, I.Env.top(ev), bank)), U32.from_nat(Fr.Alt(1n, I.Env.top(ev), bank)), 1, I.Env.two(ev), 4294967295, b, r, u, i))

def full.has(short: Bool, us: Tr.Vs(), +i: Bool, +x: U32, h: S.Vars.has(us, Bool.pick(U32, i, Ma.Pc(), Ma.Fp()), x)) -> S.Vars.has(Su.Full(short, us), Bool.pick(U32, i, Ma.Pc(), Ma.Fp()), x):
  match short us i h:
    case False{} _ _ h0:
      h0
    case True{} Nil{} _ h0:
      h0
    case True{} Con{_, Nil{}} True{} h0:
      h0
    case True{} Con{_, Nil{}} False{} h0:
      h0
    case True{} Con{_, Con{_, _}} True{} h0:
      h0
    case True{} Con{_, Con{_, _}} False{} h0:
      h0

def same(+vs: Tr.Vs(), +i: U32, +x: U32, +y: U32, a: S.Vars.has(vs, i, x), b: S.Vars.has(vs, i, y)) -> {x == y : U32}:
  K.some.inj(U32, x, y, Equal.trans(Maybe<&2, U32>, Some{x}, Me.At(U32, vs, i, 0), Some{y}, Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, i, 0), Some{x}, a), b))

def comes.at(+how: Isq.How, +n: Lr.Nums, +two: Nat, +nr: Ck.Rule, +us: Tr.Vs(), +m: Mm.Buffers, +r: Md.Rest, +most: U32, d: S.Cpu, +bg: Lo.Big(m), +g: Hs.Moves(m, F.Sees(us, m, r, most)), f: Tr.From(two, F.Full(us, most), d), h: Hp.Ex(U32, fp => Hp.Ex(U32, pc => Gc.And(Gc.And(S.Vars.has(us, Ma.Pc(), pc), S.Vars.has(us, Ma.Fp(), fp)), Isq.How.ins(how, n, Gr.U(two), nr, m, pc, fp))))) -> Ho.Comes.at(how, nr, n, Gr.U(two), F.Sees(us, m, r, most), d):
  match d f:
    case S.Cpu{+pc2, +fp2, _, _, _} f0:
      (_, ((c1, (c2, _)), _)) = f0
      (+fp, (+pc, ((a, b), i))) = h
      %same(F.Full(us, most), Ma.Pc(), pc, pc2, full.has(Su.Short(us, most), us, True{}, pc, a), c1) : Isq.How.ins(how, n, Gr.U(two), nr, F.Sees(us, m, r, most), _, fp2)
      %same(F.Full(us, most), Ma.Fp(), fp, fp2, full.has(Su.Short(us, most), us, False{}, fp, b), c2) : Isq.How.ins(how, n, Gr.U(two), nr, F.Sees(us, m, r, most), pc, _)
      Hs.how(how, n, Gr.U(two), nr, F.Full(us, most), m, r, most, pc, fp, bg, g, i)

def jump(+how: Isq.How, +nr: Ck.Rule, +ak: Mo.Asks, +ev: I.Env, +waits: Bool, +us: Tr.Vs(), +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, +ws: Tr.Vs(), +m2: Mm.Buffers, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +f: Gc.And(Tr.From(Nat.double(I.Env.top(ev)), F.Full(us, most), d), S.Vars.cpu(ws, d1)), +tz: N.Turned(Nat.double(I.Env.top(ev)), F.Full(us, most), F.Sees(us, m, r, most), ws, m2), +tv: N.Turned(Nat.double(I.Env.top(ev)), F.Full(us, most), v, ws, u),
  +te: {F.Turn.touches(F.Full(us, most), v) == F.Turn.touches(F.Full(us, most), F.Sees(us, m, r, most)) : T.Touches()}, +al: Ho.Alive(F.Full(us, most)), +mo: Yes(Mo.Turn.more(ak, F.Full(us, most), F.Sees(us, m, r, most))), +mv: Yes(Mo.Turn.more(ak, F.Full(us, most), v)), +h: Facts(Iq.Hop(nr), waits, F.Full(us, most), F.Sees(us, m, r, most), v), +bg: Lo.Big(m), +g: Hs.Moves(m, F.Sees(us, m, r, most)), i: Itq.Ins.at(how, nr, ev, Md.Cfg.on{us, m, b, r})) -> Ho.Jump(how, nr, ak, I.Env.n(ev), Nat.double(I.Env.top(ev)), d, v, d1, u):
  (f0, _) = f
  (F.Full(us, most), (F.Sees(us, m, r, most), (ws, (both(Iq.Hop(nr), nr, ak, {==}, waits, Nat.double(I.Env.top(ev)), us, m, r, most, ws, m2, d, v, d1, u, f, tz, tv, te, al, mo, mv, h), comes.at(how, I.Env.n(ev), Nat.double(I.Env.top(ev)), nr, us, m, r, most, d, bg, g, f0, (%Nm.u32.from(Nat.double(I.Env.top(ev))) : Hp.Ex(U32, fp => Jumps.at(how, I.Env.n(ev), _, nr, fp, Md.Cfg.on{us, m, b, r})); jumps.is(how, nr, ev, Md.Cfg.on{us, m, b, r}, i)))))))
