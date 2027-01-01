# What a walk keeps, side by side
# ===============================
#
# For Ways.hops.law of ./lanes_hops.bend. Inv: what goes along with a walk of the model and the lane, besides what Par of ./lanes_follow.bend says. Each side of a Par keeps it (LEMMAS turn.in, turn.jump, bulk, front, end, ask, rest).

import Base
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/ins.bend as I
import ../../Link/proofs/lane_floor.bend as Fl
import ../../Link/proofs/lane_start.bend as Ln
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/ruled_ins.bend as Iq
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Link/proofs/ruled_ins_step.bend as Isq
import ../../Link/proofs/ruled_ins_turns.bend as Itq
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/host/awake.bend as Aw
import ../../Machine/proofs/host/kept.bend as Kt
import ../../Machine/proofs/host/live.bend as Li
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/mark.bend as Mk
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/rule.bend as Qr
import ../../Machine/proofs/host/more.bend as Mo
import ../../Machine/proofs/host/sure.bend as Su
import ../../Machine/proofs/may_loose.bend as Ls
import ../../Machine/proofs/may_memory.bend as Mz
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/tail.bend as Kn
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/writes.bend as W
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_follow.bend as F
import ./lanes_follow_keeps.bend as Kp
import ./lanes_follow_swells.bend as Sw
import ./lanes_follow_tail_turn.bend as Tt
import ./lanes_follow_turn.bend as Fu
import ./lanes_hops.bend as Ho
import ./lanes_hops_more.bend as Hm
import ./lanes_hops_arrive.bend as Ha
import ./lanes_hops_begin.bend as Hb
import ./lanes_hops_kept.bend as Hk
import ./lanes_hops_sees.bend as Hs
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_track.bend as Tr
import ./lanes_ways.bend as Wy
import ../../Link/proofs/lane_floor.bend as Flo
import ./lanes_hops_fine.bend as Fi
import ./lanes_hops_keep.bend as He
import ./lanes_hops_own.bend as Ow
import ./lanes_hops_turn.bend as Ht

def Two(+ev: I.Env) -> Nat:
  Nat.double(I.Env.top(ev))

def Inv(+ev: I.Env, +waits: Bool, +v: Mm.Buffers, +c: Md.Cfg) -> Data:
  Gc.And(Hb.Clean(Md.Has.host(I.Env.most(ev)), I.Env.top(ev), v), Gc.And(Ha.Knows.at(Md.Has.host(I.Env.most(ev)), waits, v, c), Fi.Sound(c)))

def big(+top: Nat, +m: Mm.Buffers, +v: Mm.Buffers, +most: U32, +waits: Bool, al: F.Alike(Nat.double(top), most, waits, m, v), s: Ln.Slice(top, v)) -> Lo.Big(m):
  (em, _) = al
  (_, sf) = s
  Flo.big(m, top, em, sf)

def big.on(+top: Nat, +us: Tr.Vs(), +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +d: S.Cpu, +v: Mm.Buffers, +most: U32, +waits: Bool, +s: Ln.Slice(top, v), h: F.Meets(Nat.double(top), most, waits, Md.Cfg.on{us, m, 1n+b, r}, d, v)) -> Lo.Big(m):
  (_, +al) = h
  big(top, m, v, most, waits, al, s)

# A turn
# ------

# what there is before the turn from c to c1. X: what the rule says of it
def Bundle(+ev: I.Env, +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +c: Md.Cfg, +c1: Md.Cfg) -> Data:
  Gc.And(Gc.And(F.Meets(Two(ev), I.Env.most(ev), waits, c, d, v), F.Meets(Two(ev), I.Env.most(ev), False{}, c1, d1, u)), Gc.And(Gc.And(F.Heeds(waits, c), F.Swells(I.Env.most(ev), c, c1)), Gc.And(Ha.Knows.at(Md.Has.host(I.Env.most(ev)), waits, v, c), Fi.Sound(c))))

def Both(+ev: I.Env, +us: Tr.Vs(), +m: Mm.Buffers, +r: Md.Rest, +ws: Tr.Vs(), +m2: Mm.Buffers, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Tr.From(Two(ev), F.Full(us, I.Env.most(ev)), d), S.Vars.cpu(ws, d1)), Gc.And(Gc.And(N.Turned(Two(ev), F.Full(us, I.Env.most(ev)), F.Sees(us, m, r, I.Env.most(ev)), ws, m2), N.Turned(Two(ev), F.Full(us, I.Env.most(ev)), v, ws, u)),
    Gc.And(F.Sights(Two(ev), I.Env.most(ev), F.Full(us, I.Env.most(ev)), F.Sees(us, m, r, I.Env.most(ev)), v), {F.Turn.touches(F.Full(us, I.Env.most(ev)), v) == F.Turn.touches(F.Full(us, I.Env.most(ev)), F.Sees(us, m, r, I.Env.most(ev))) : T.Touches()})))

def after(+ev: I.Env, +waits: Bool, +q: Qr.Rule, +us: Tr.Vs(), +m: Mm.Buffers, +r: Md.Rest, +ws: Tr.Vs(), +m2: Mm.Buffers, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +bo: Both(ev, us, m, r, ws, m2, d, v, d1, u), +bg: Lo.Big(m), +cl: Hb.Clean(Md.Has.host(I.Env.most(ev)), I.Env.top(ev), v),
  +kn: Hk.Knows(Md.Has.host(I.Env.most(ev)), waits, m, v), +g: Gc.Alt({Md.Has.host(I.Env.most(ev)) == False{} : Bool}, Hk.Grows(m, m2)), +al: F.Alike(Two(ev), I.Env.most(ev), False{}, m2, u), h: Ht.Facts(q, waits, F.Full(us, I.Env.most(ev)), F.Sees(us, m, r, I.Env.most(ev)), v)) ->
  Gc.And(Hb.Clean(Md.Has.host(I.Env.most(ev)), I.Env.top(ev), u), Hk.Knows(Md.Has.host(I.Env.most(ev)), False{}, m2, u)):
  ((+f, +cp), ((_, +tv), (_, +te))) = bo
  (_, (+may, +lo)) = h
  (He.clean.turn(Md.Has.host(I.Env.most(ev)), I.Env.top(ev), F.Full(us, I.Env.most(ev)), d, v, ws, d1, u, f, cp, tv, Su.Turn.two(F.Full(us, I.Env.most(ev))), lo, cl),
    He.turn(Md.Has.host(I.Env.most(ev)), waits, Two(ev), us, m, r, I.Env.most(ev), v, ws, u, m2, bg, tv, te, may, g, Ha.like.of(Two(ev), I.Env.most(ev), False{}, m2, u, al), kn))

def inv.on(+ev: I.Env, +u: Mm.Buffers, +us: Tr.Vs(), +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +s: Fi.Sound(Md.Cfg.on{us, m, b, r}), h: Gc.And(Hb.Clean(Md.Has.host(I.Env.most(ev)), I.Env.top(ev), u), Hk.Knows(Md.Has.host(I.Env.most(ev)), False{}, m, u))) -> Inv(ev, False{}, u, Md.Cfg.on{us, m, b, r}):
  (+cl, +kn) = h
  (cl, (kn, s))

# the turn is one with turns left, and no operation with a mark
def Turns(+us: Tr.Vs(), +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32) -> Data:
  Gc.And(Ho.Alive(F.Full(us, most)), Gc.And(Ht.Off(Mk.Cfg.mark(Md.Cfg.on{us, m, 1n+b, r})), S.Vars.has(us, Ma.Run(), 1)))

def turn.at(+ev: I.Env, +ep: {Md.Plain(I.Env.most(ev)) == False{} : Bool}, +waits: Bool, +q: Qr.Rule, +us: Tr.Vs(), +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +ws: Tr.Vs(), +m2: Mm.Buffers, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +bo: Both(ev, us, m, r, ws, m2, d, v, d1, u), +cl: Hb.Clean(Md.Has.host(I.Env.most(ev)), I.Env.top(ev), v),
  h: Bundle(ev, waits, d, v, d1, u, Md.Cfg.on{us, m, 1n+b, r}, Md.Cfg.on{Fu.Last(Su.Short(us, I.Env.most(ev)), ws), m2, b, r}), +s: Fi.Sound(Md.Cfg.on{Fu.Last(Su.Short(us, I.Env.most(ev)), ws), m2, b, r}),
  +e: {Mk.Step(Md.Cfg.on{us, m, 1n+b, r}, I.Env.most(ev)) == Su.Shut(Su.Short(us, I.Env.most(ev)), Md.Cfg.on{ws, m2, b, r}) : Md.Cfg}, +k: Ht.Yes(Kt.Step.kept(q, Md.Cfg.on{us, m, 1n+b, r}, I.Env.most(ev)))) ->
  Gc.And(Gc.And(Ht.Facts(q, waits, F.Full(us, I.Env.most(ev)), F.Sees(us, m, r, I.Env.most(ev)), v), Turns(us, m, b, r, I.Env.most(ev))), Inv(ev, False{}, u, Md.Cfg.on{Fu.Last(Su.Short(us, I.Env.most(ev)), ws), m2, b, r})):
  ((+f, _), (_, (_, +te))) = bo
  (((_, +al), (_, +al1)), (((+nx, (+h1, +er)), +g), (+kn, _))) = h
  +fa = {Ht.facts(q, waits, us, m, b, r, I.Env.most(ev), ws, m2, r, v, h1, nx, er, te, e, k) : Ht.Facts(q, waits, F.Full(us, I.Env.most(ev)), F.Sees(us, m, r, I.Env.most(ev)), v)}
  ((fa, (Ht.alive(us, I.Env.most(ev), Two(ev), d, ep, h1, f), (Ht.no.mark(Mk.Cfg.mark(Md.Cfg.on{us, m, 1n+b, r}), us, m, b, r, I.Env.most(ev), ws, m2, r, e), h1))), inv.on(ev, u, Fu.Last(Su.Short(us, I.Env.most(ev)), ws), m2, b, r, s, after(ev, waits, q, us, m, r, ws, m2, d, v, d1, u, bo, big(I.Env.top(ev), m, v, I.Env.most(ev), waits, al, Ha.slice.of(Md.Has.host(I.Env.most(ev)), I.Env.top(ev), v, cl)), cl, kn, g, al1, fa)))

# the turn from c, with what the rule q says of it
def Known(+ev: I.Env, +waits: Bool, +q: Qr.Rule, +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers) -> Data:
  Hp.Ex(Tr.Vs(), us => Hp.Ex(Mm.Buffers, m => Hp.Ex(Nat, b => Hp.Ex(Md.Rest, r => Hp.Ex(Tr.Vs(), ws => Hp.Ex(Mm.Buffers, m2 => Gc.And({c == Md.Cfg.on{us, m, 1n+b, r} : Md.Cfg}, Gc.And(Both(ev, us, m, r, ws, m2, d, v, d1, u), Gc.And(Gc.And(Ht.Facts(q, waits, F.Full(us, I.Env.most(ev)), F.Sees(us, m, r, I.Env.most(ev)), v), Turns(us, m, b, r, I.Env.most(ev))), Inv(ev, False{}, u, Mk.Step(c, I.Env.most(ev))))))))))))

def known.of(+ev: I.Env, +waits: Bool, +q: Qr.Rule, +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +us: Tr.Vs(), +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +ws: Tr.Vs(), +m2: Mm.Buffers, +ec: {c == Md.Cfg.on{us, m, 1n+b, r} : Md.Cfg}, +bo: Both(ev, us, m, r, ws, m2, d, v, d1, u), +c1: Md.Cfg, +e1: {Mk.Step(c, I.Env.most(ev)) == c1 : Md.Cfg},
  h: Gc.And(Gc.And(Ht.Facts(q, waits, F.Full(us, I.Env.most(ev)), F.Sees(us, m, r, I.Env.most(ev)), v), Turns(us, m, b, r, I.Env.most(ev))), Inv(ev, False{}, u, c1))) -> Known(ev, waits, q, c, d, v, d1, u):
  (+fa, +i) = h
  (us, (m, (b, (r, (ws, (m2, (ec, (bo, (fa, (%Equal.sym(Md.Cfg, Mk.Step(c, I.Env.most(ev)), c1, e1) : Inv(ev, False{}, u, _); i))))))))))

# LEMMA
def known(+ev: I.Env, +ep: {Md.Plain(I.Env.most(ev)) == False{} : Bool}, +waits: Bool, +q: Qr.Rule, +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, t: F.Turn.both(Two(ev), I.Env.most(ev), c, d, v, d1, u), +h: Bundle(ev, waits, d, v, d1, u, c, Mk.Step(c, I.Env.most(ev))), +s: Fi.Sound(c), +cl: Hb.Clean(Md.Has.host(I.Env.most(ev)), I.Env.top(ev), v), +k: Ht.Yes(Kt.Step.kept(q, c, I.Env.most(ev)))) -> Known(ev, waits, q, c, d, v, d1, u):
  (+us, (+m, (+b, (+r, (+ws, (+m2, ((+ec, +e), +bo))))))) = t
  +most = I.Env.most(ev)
  +c0 = {Md.Cfg.on{us, m, 1n+b, r} : Md.Cfg}
  +c1 = {Md.Cfg.on{Fu.Last(Su.Short(us, most), ws), m2, b, r} : Md.Cfg}
  +e1 = {Equal.trans(Md.Cfg, Mk.Step(c, most), Su.Shut(Su.Short(us, most), Md.Cfg.on{ws, m2, b, r}), c1, e, Fu.shut(Su.Short(us, most), ws, m2, b, r)) : {Mk.Step(c, most) == c1 : Md.Cfg}}
  +h1 = {(%e1 : Bundle(ev, waits, d, v, d1, u, c, _); h) : Bundle(ev, waits, d, v, d1, u, c, c1)}
  known.of(ev, waits, q, c, d, v, d1, u, us, m, b, r, ws, m2, ec, bo, c1, e1,
    turn.at(ev, ep, waits, q, us, m, b, r, ws, m2, d, v, d1, u, bo, cl, (%ec : Bundle(ev, waits, d, v, d1, u, _, c1); h1), (%e1 : Fi.Sound(_); Fi.sound.step(c, most, s)), (%ec : {Mk.Step(_, most) == Su.Shut(Su.Short(us, most), Md.Cfg.on{ws, m2, b, r}) : Md.Cfg}; e), (%ec : Ht.Yes(Kt.Step.kept(q, _, most)); k)))

# what the step does beyond its rule
def one.not() -> {U32.is_eq(1, 0) == False{} : Bool}:
  {==}

def more.of(+inside: Bool, +ak: Mo.Asks, +us: Tr.Vs(), +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, +nm: Ht.Off(Mk.Cfg.mark(Md.Cfg.on{us, m, 1n+b, r})), +h1: S.Vars.has(us, Ma.Run(), 1), h: Hm.More.at(inside, ak, Md.Cfg.on{us, m, 1n+b, r}, most)) -> Hm.Turn.more(inside, ak, F.Full(us, most), F.Sees(us, m, r, most)):
  match h:
    case Tuple{Inl{+e}, _}:
      K.ft(Hm.Turn.more(inside, ak, F.Full(us, most), F.Sees(us, m, r, most)), (%e : {_ == False{} : Bool}; nm))
    case Tuple{Inr{Inl{+e}}, _}:
      K.ft(Hm.Turn.more(inside, ak, F.Full(us, most), F.Sees(us, m, r, most)), (%K.some.inj(U32, 1, 0, Equal.trans(Maybe<&2, U32>, Some{1}, Me.At(U32, us, Ma.Run(), 0), Some{0}, Equal.sym(Maybe<&2, U32>, Me.At(U32, us, Ma.Run(), 0), Some{1}, h1), e)) : {U32.is_eq(_, 0) == False{} : Bool}; one.not()))
    case Tuple{Inr{Inr{Tuple{+t, _}}}, _}:
      t

def more.fst(inside: Bool, +ak: Mo.Asks, +us: Tr.Vs(), +z: Mm.Buffers, h: Hm.Turn.more(inside, ak, us, z)) -> Ht.Yes(Mo.Turn.more(ak, us, z)):
  match inside h:
    case True{} Tuple{a, _}:
      a
    case False{} a:
      a

# what the turn of the lane does beyond its rule
def lane(+ev: I.Env, +ak: Mo.Asks, +waits: Bool, +us: Tr.Vs(), +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +ws: Tr.Vs(), +m2: Mm.Buffers, +d: S.Cpu, +v: Mm.Buffers, +u: Mm.Buffers, +cl: Hb.Clean(Md.Has.host(I.Env.most(ev)), I.Env.top(ev), v), +me: F.Meets(Two(ev), I.Env.most(ev), waits, Md.Cfg.on{us, m, 1n+b, r}, d, v), +si: F.Sights(Two(ev), I.Env.most(ev), F.Full(us, I.Env.most(ev)), F.Sees(us, m, r, I.Env.most(ev)), v), +tz: N.Turned(Two(ev), F.Full(us, I.Env.most(ev)), F.Sees(us, m, r, I.Env.most(ev)), ws, m2), +tv: N.Turned(Two(ev), F.Full(us, I.Env.most(ev)), v, ws, u),
  +te: {F.Turn.touches(F.Full(us, I.Env.most(ev)), v) == F.Turn.touches(F.Full(us, I.Env.most(ev)), F.Sees(us, m, r, I.Env.most(ev))) : T.Touches()}, +ao: Ht.Yes(Ho.Alone(ak, Md.Has.host(I.Env.most(ev)))), +mo: Ht.Yes(Mo.Turn.more(ak, F.Full(us, I.Env.most(ev)), F.Sees(us, m, r, I.Env.most(ev))))) -> Ht.Yes(Mo.Turn.more(ak, F.Full(us, I.Env.most(ev)), v)):
  (_, +al) = me
  Ow.lane(ak, Two(ev), I.Env.most(ev), waits, us, m, r, m2, v, ws, u, big(I.Env.top(ev), m, v, I.Env.most(ev), waits, al, Ha.slice.of(Md.Has.host(I.Env.most(ev)), I.Env.top(ev), v, cl)), al, si, tz, tv, te, ao, mo)

# LEMMA: a turn inside a function
def turn.in(+ev: I.Env, +nr: Ck.Rule, +ak: Mo.Asks, +waits: Bool, +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +mo: Hm.More.at(True{}, ak, c, I.Env.most(ev)), +cl: Hb.Clean(Md.Has.host(I.Env.most(ev)), I.Env.top(ev), v), +me: F.Meets(Two(ev), I.Env.most(ev), waits, c, d, v), +ao: Ht.Yes(Ho.Alone(ak, Md.Has.host(I.Env.most(ev)))), h: Known(ev, waits, Iq.Host(nr), c, d, v, d1, u)) -> Gc.And(Ho.Inside(nr, ak, Two(ev), d, v, d1, u), Inv(ev, False{}, u, Mk.Step(c, I.Env.most(ev)))):
  (+us, (+m, (+b, (+r, (+ws, (+m2, (+ec, ((+f, ((+tz, +tv), (+si, +te))), ((+fa, (+al, (+nm, +h1))), +i))))))))) = h
  +m0 = {more.of(True{}, ak, us, m, b, r, I.Env.most(ev), nm, h1, (%ec : Hm.More.at(True{}, ak, _, I.Env.most(ev)); mo)) : Hm.Turn.more(True{}, ak, F.Full(us, I.Env.most(ev)), F.Sees(us, m, r, I.Env.most(ev)))}
  +me0 = {(%ec : F.Meets(Two(ev), I.Env.most(ev), waits, _, d, v); me) : F.Meets(Two(ev), I.Env.most(ev), waits, Md.Cfg.on{us, m, 1n+b, r}, d, v)}
  (Ht.inside(nr, ak, waits, Two(ev), us, m, r, I.Env.most(ev), ws, m2, d, v, d1, u, f, tz, tv, te, al, m0, lane(ev, ak, waits, us, m, b, r, ws, m2, d, v, u, cl, me0, si, tz, tv, te, ao, more.fst(True{}, ak, F.Full(us, I.Env.most(ev)), F.Sees(us, m, r, I.Env.most(ev)), m0)), fa), i)

# LEMMA: the turn of a jump, behind the start of the function f
def turn.jump(+ev: I.Env, +nr: Ck.Rule, +ak: Mo.Asks, +waits: Bool, +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +how: Isq.How, +f0: Nt.Fn, +s: Fi.Sound(c), +cl: Hb.Clean(Md.Has.host(I.Env.most(ev)), I.Env.top(ev), v), +me: F.Meets(Two(ev), I.Env.most(ev), waits, c, d, v), +i: Itq.Ins.at(how, nr, I.Env.at(ev, f0), c), +mo: Hm.More.at(False{}, ak, c, I.Env.most(ev)), +ao: Ht.Yes(Ho.Alone(ak, Md.Has.host(I.Env.most(ev)))), h: Known(ev, waits, Iq.Hop(nr), c, d, v, d1, u)) ->
  Gc.And(Ho.Jump(how, nr, ak, I.Env.n(I.Env.at(ev, f0)), Two(ev), d, v, d1, u), Inv(ev, False{}, u, Mk.Step(c, I.Env.most(ev)))):
  (+us, (+m, (+b, (+r, (+ws, (+m2, (+ec, ((+f, ((+tz, +tv), (+si, +te))), ((+fa, (+al, (+nm, +h1))), +iv))))))))) = h
  +m0 = {more.of(False{}, ak, us, m, b, r, I.Env.most(ev), nm, h1, (%ec : Hm.More.at(False{}, ak, _, I.Env.most(ev)); mo)) : Hm.Turn.more(False{}, ak, F.Full(us, I.Env.most(ev)), F.Sees(us, m, r, I.Env.most(ev)))}
  +me0 = {(%ec : F.Meets(Two(ev), I.Env.most(ev), waits, _, d, v); me) : F.Meets(Two(ev), I.Env.most(ev), waits, Md.Cfg.on{us, m, 1n+b, r}, d, v)}
  (Ht.jump(how, nr, ak, I.Env.at(ev, f0), waits, us, m, 1n+b, r, I.Env.most(ev), ws, m2, d, v, d1, u, f, tz, tv, te, al, m0, lane(ev, ak, waits, us, m, b, r, ws, m2, d, v, u, cl, me0, si, tz, tv, te, ao, m0), fa, big.on(I.Env.top(ev), us, m, b, r, d, v, I.Env.most(ev), waits, Ha.slice.of(Md.Has.host(I.Env.most(ev)), I.Env.top(ev), v, cl), (%ec : F.Meets(Two(ev), I.Env.most(ev), waits, _, d, v); me)), Fi.moves(us, m, 1n+b, r, I.Env.most(ev), (%ec : Fi.Sound(_); s)), (%ec : Itq.Ins.at(how, nr, I.Env.at(ev, f0), _); i)), iv)
