# The other steps of the joined walk keep what the lane knows
# ===========================================================
#
# For Ways.hops.law of ./lanes_hops.bend. Inv of ./lanes_hops_step.bend holds of the buffers of the lane and the machine of the model along the whole way. ./lanes_hops_step.bend has the turn. Here is each other side of Par of ./lanes_follow.bend:
#
#   bulk    an operation with a mark, that both do
#   front   the model takes a turn where the lane does an operation with a mark that changes nothing
#   end     the model ends a dispatch, and the lane does nothing
#   ask     the model takes the answer of the host, and so does the lane
#   rest    the lane takes an answer that gives pages, and the model does nothing

import Base
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../Link/proofs/ins.bend as I
import ../../Machine/proofs/host/kept.bend as Kt
import ../../Machine/proofs/host/mark.bend as Mk
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/rule.bend as Qr
import ../../Machine/proofs/host/sure.bend as Su
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/writes.bend as W
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_follow.bend as F
import ./lanes_follow_bulk.bend as Fb
import ./lanes_hops_arrive.bend as Ha
import ./lanes_hops_begin.bend as Hb
import ./lanes_hops_fine.bend as Fi
import ./lanes_hops_keep.bend as He
import ./lanes_hops_kept.bend as Hk
import ./lanes_hops_step.bend as Hq
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_track.bend as Tr

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Host(+ev: I.Env) -> Bool:
  Md.Has.host(I.Env.most(ev))

# With a step of the model
# ------------------------

# LEMMA: nobody asks at v, and the lane keeps its count of the pages of the memory
def still(+ev: I.Env, +waits: Bool, +w1: Bool, c: Md.Cfg, c1: Md.Cfg, +d1: S.Cpu, +v: Mm.Buffers, +u: Mm.Buffers, +v0: S.Control.is(v, 0, 0), +w: F.Word.same(v, u, 34), +e: F.Size.same(v, u, 1), +cl: Hb.Clean(Host(ev), I.Env.top(ev), u),
  g: F.Swells(I.Env.most(ev), c, c1), me: F.Meets(Hq.Two(ev), I.Env.most(ev), w1, c1, d1, u), kn: Ha.Knows.at(Host(ev), waits, v, c), s: Fi.Sound(c1)) -> Hq.Inv(ev, False{}, u, c1):
  match c c1 g me kn s:
    case Md.Cfg.on{+us, +m, +b, +r} Md.Cfg.on{+us1, +m1, +b1, +r1} g0 Tuple{_, +al} kn0 +s0:
      (cl, (He.stays(Host(ev), waits, m, v, m1, u, v0, w, e, g0, Ha.like.of(Hq.Two(ev), I.Env.most(ev), w1, m1, u, al), kn0), s0))
    case Md.Cfg.on{+us, +m, +b, +r} Md.Cfg.end{+x} g0 _ _ _:
      Empty.absurd(Hq.Inv(ev, False{}, u, Md.Cfg.end{x}), g0)
    case Md.Cfg.on{+us, +m, +b, +r} Md.Cfg.bad{} g0 _ _ _:
      Empty.absurd(Hq.Inv(ev, False{}, u, Md.Cfg.bad{}), g0)
    case Md.Cfg.end{_} +c2 g0 _ _ _:
      Empty.absurd(Hq.Inv(ev, False{}, u, c2), g0)
    case Md.Cfg.bad{} +c2 g0 _ _ _:
      Empty.absurd(Hq.Inv(ev, False{}, u, c2), g0)

# LEMMA: the host answers, and then the program has not read the answer
def asked(+ev: I.Env, +waits: Bool, c: Md.Cfg, c1: Md.Cfg, +d1: S.Cpu, +v: Mm.Buffers, +u: Mm.Buffers, +cl: Hb.Clean(Host(ev), I.Env.top(ev), u), +a: F.Answers(Host(ev), I.Env.most(ev), v, u),
  g: F.Swells(I.Env.most(ev), c, c1), fe: F.Fed(I.Env.most(ev), c1, v, u), me: F.Meets(Hq.Two(ev), I.Env.most(ev), True{}, c1, d1, u), kn: Ha.Knows.at(Host(ev), waits, v, c), s: Fi.Sound(c1)) -> Hq.Inv(ev, True{}, u, c1):
  match c c1 g fe me kn s:
    case Md.Cfg.on{+us, +m, +b, +r} Md.Cfg.on{+us1, +m1, +b1, +r1} g0 fe0 Tuple{_, +al} kn0 +s0:
      (cl, (He.asked(Host(ev), I.Env.most(ev), waits, m, v, m1, u, g0, Ha.like.of(Hq.Two(ev), I.Env.most(ev), True{}, m1, u, al), a, fe0, kn0), s0))
    case Md.Cfg.on{+us, +m, +b, +r} Md.Cfg.end{+x} g0 _ _ _ _:
      Empty.absurd(Hq.Inv(ev, True{}, u, Md.Cfg.end{x}), g0)
    case Md.Cfg.on{+us, +m, +b, +r} Md.Cfg.bad{} g0 _ _ _ _:
      Empty.absurd(Hq.Inv(ev, True{}, u, Md.Cfg.bad{}), g0)
    case Md.Cfg.end{_} +c2 g0 _ _ _ _:
      Empty.absurd(Hq.Inv(ev, True{}, u, c2), g0)
    case Md.Cfg.bad{} +c2 g0 _ _ _ _:
      Empty.absurd(Hq.Inv(ev, True{}, u, c2), g0)

# The sides
# ---------

# the lane does an operation with a mark: nobody asks
def bulk.zero(+d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +two: Nat, s: Tr.Step(Tr.Act.bulk{d1, u}, two, d, v, d1, u, Nil{})) -> S.Control.is(v, 0, 0):
  (_, (_, (_, (_, ((_, (_, ((v0, _), _))), _))))) = s
  v0

def bulk.may(k: Bool, +q: Qr.Rule, +us: Tr.Vs(), +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, +us2: Tr.Vs(), +m2: Mm.Buffers, +b2: Nat, +r2: Md.Rest, ek: {k == True{} : Bool},
  e: {Bool.pick(Md.Cfg, k, Mk.Mark(Md.Cfg.on{us, m, b, r}), Su.Step(Md.Cfg.on{us, m, b, r}, most)) == Md.Cfg.on{us2, m2, b2, r2} : Md.Cfg},
  h: Yes(Bool.pick(Bool, k, Mk.Mark.may(Qr.Rule.zo(q), Md.Cfg.on{us, m, b, r}, Mk.Mark(Md.Cfg.on{us, m, b, r})), Qr.Guard(q, Md.Cfg.on{us, m, b, r}, Su.Step(Md.Cfg.on{us, m, b, r}, most), most)))) -> Yes(Mk.Touches.may(Mk.Turn.touches(us, m))):
  match k:
    case True{}:
      Fb.touches.of(Qr.Rule.zo(q), us, m, b, r, Mk.Mark(Md.Cfg.on{us, m, b, r}), us2, m2, b2, r2, e, h)
    case False{}:
      K.ff(Yes(Mk.Touches.may(Mk.Turn.touches(us, m))), ek)

# LEMMA
def bulk(+ev: I.Env, +q: Qr.Rule, +waits: Bool, +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, t: F.Bulk.both(Hq.Two(ev), I.Env.most(ev), c, d, v, d1, u), +g: F.Swells(I.Env.most(ev), c, Mk.Step(c, I.Env.most(ev))), +me: F.Meets(Hq.Two(ev), I.Env.most(ev), False{}, Mk.Step(c, I.Env.most(ev)), d1, u),
  +k: Yes(Kt.Step.kept(q, c, I.Env.most(ev))), h: Hq.Inv(ev, waits, v, c)) -> Hq.Inv(ev, False{}, u, Mk.Step(c, I.Env.most(ev))):
  (+us, (+m, (+b, (+r, (+ws, (+m2, ((+ec, (+mk, +e)), (_, ((_, +run), (+st, +te)))))))))) = t
  (+cl, (+kn, +s)) = h
  +most = I.Env.most(ev)
  +ma = {bulk.may(Mk.Cfg.mark(Md.Cfg.on{us, m, b, r}), q, us, m, b, r, most, Mk.Regs(us, ws), m2, b, Mk.Taken(r), (%ec : {Mk.Cfg.mark(_) == True{} : Bool}; mk), (%ec : {Mk.Step(_, most) == Md.Cfg.on{Mk.Regs(us, ws), m2, b, Mk.Taken(r)} : Md.Cfg}; e), (%ec : Yes(Kt.Step.kept(q, _, most)); k)) : Yes(Mk.Touches.may(Mk.Turn.touches(us, m)))}
  still(ev, waits, False{}, c, Mk.Step(c, most), d1, v, u, bulk.zero(d, v, d1, u, Hq.Two(ev), st), He.bulk.word(us, m, v, ws, u, 34, {==}, run, te, ma), He.bulk.size(us, v, ws, u, 1, run),
    He.clean.bulk(Host(ev), I.Env.top(ev), us, m, ws, d, v, d1, u, run, te, ma, st, cl), g, me, kn, Fi.sound.step(c, most, s))

# LEMMA
def front(+ev: I.Env, +waits: Bool, +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, t: F.Front.both(Hq.Two(ev), I.Env.most(ev), c, d, v, d1, u), +g: F.Swells(I.Env.most(ev), c, Mk.Step(c, I.Env.most(ev))), +me: F.Meets(Hq.Two(ev), I.Env.most(ev), False{}, Mk.Step(c, I.Env.most(ev)), d1, u),
  h: Hq.Inv(ev, waits, v, c)) -> Hq.Inv(ev, False{}, u, Mk.Step(c, I.Env.most(ev))):
  (_, (+st, +e)) = t
  (+cl, (+kn, +s)) = h
  still(ev, waits, False{}, c, Mk.Step(c, I.Env.most(ev)), d1, v, u, bulk.zero(d, v, d1, u, Hq.Two(ev), st), (%Equal.sym(Mm.Buffers, u, v, e) : F.Word.same(v, _, 34); {==}), (%Equal.sym(Mm.Buffers, u, v, e) : F.Size.same(v, _, 1); {==}),
    (%Equal.sym(Mm.Buffers, u, v, e) : Hb.Clean(Host(ev), I.Env.top(ev), _); cl), g, me, kn, Fi.sound.step(c, I.Env.most(ev), s))

def zero(+ev: I.Env, +waits: Bool, c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +cl: Hb.Clean(Host(ev), I.Env.top(ev), v), o: F.Over(c, 0), me: F.Meets(Hq.Two(ev), I.Env.most(ev), waits, c, d, v)) -> S.Control.is(v, 0, 0):
  match c o me:
    case Md.Cfg.on{_, +m, _, _} Tuple{_, +m0} Tuple{_, +al}:
      Ha.start.word(I.Env.top(ev), I.Env.most(ev), waits, m, v, m0, al, Ha.slice.of(Host(ev), I.Env.top(ev), v, cl))
    case Md.Cfg.end{_} o0 _:
      Empty.absurd(S.Control.is(v, 0, 0), o0)
    case Md.Cfg.bad{} o0 _:
      Empty.absurd(S.Control.is(v, 0, 0), o0)

# LEMMA
def end(+ev: I.Env, +waits: Bool, +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +o: F.Over(c, 0), +m0: F.Meets(Hq.Two(ev), I.Env.most(ev), waits, c, d, v), +g: F.Swells(I.Env.most(ev), c, Mk.Step(c, I.Env.most(ev))), +me: F.Meets(Hq.Two(ev), I.Env.most(ev), waits, Mk.Step(c, I.Env.most(ev)), d, v),
  h: Hq.Inv(ev, waits, v, c)) -> Hq.Inv(ev, False{}, v, Mk.Step(c, I.Env.most(ev))):
  (+cl, (+kn, +s)) = h
  still(ev, waits, waits, c, Mk.Step(c, I.Env.most(ev)), d, v, v, zero(ev, waits, c, d, v, cl, o, m0), {==}, {==}, cl, g, me, kn, Fi.sound.step(c, I.Env.most(ev), s))

# LEMMA
def ask(+ev: I.Env, +waits: Bool, +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +u: Mm.Buffers, +b: N.Break.puts(v, u, Hq.Two(ev)), +p: F.Puts(Host(ev), I.Env.most(ev), v, u), +fe: F.Fed(I.Env.most(ev), Mk.Step(c, I.Env.most(ev)), v, u),
  +g: F.Swells(I.Env.most(ev), c, Mk.Step(c, I.Env.most(ev))), +me: F.Meets(Hq.Two(ev), I.Env.most(ev), True{}, Mk.Step(c, I.Env.most(ev)), d, u), h: Hq.Inv(ev, waits, v, c)) -> Hq.Inv(ev, True{}, u, Mk.Step(c, I.Env.most(ev))):
  (+cl, (+kn, +s)) = h
  asked(ev, waits, c, Mk.Step(c, I.Env.most(ev)), d, v, u, He.clean.host(I.Env.most(ev), I.Env.top(ev), v, u, b, p, cl), K.p2.fst(F.Answers(Host(ev), I.Env.most(ev), v, u), N.Served.low(v, u), p), g, fe, me, kn, Fi.sound.step(c, I.Env.most(ev), s))

# LEMMA: the model does nothing, and no answer waited
def rest(+ev: I.Env, +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +u: Mm.Buffers, +v0: S.Control.is(v, 0, 0), +b: N.Break.puts(v, u, Hq.Two(ev)), +p: F.Puts(Host(ev), I.Env.most(ev), v, u), me: F.Meets(Hq.Two(ev), I.Env.most(ev), False{}, c, d, u), h: Hq.Inv(ev, False{}, v, c)) -> Hq.Inv(ev, False{}, u, c):
  match c me h:
    case Md.Cfg.on{+us, +m, +n, +r} Tuple{_, +al} Tuple{+cl, Tuple{+kn, +s}}:
      (He.clean.host(I.Env.most(ev), I.Env.top(ev), v, u, b, p, cl), (He.rest(Host(ev), I.Env.most(ev), m, v, u, v0, Ha.like.of(Hq.Two(ev), I.Env.most(ev), False{}, m, u, al), K.p2.fst(F.Answers(Host(ev), I.Env.most(ev), v, u), N.Served.low(v, u), p), kn), s))
    case Md.Cfg.end{+x} e _:
      Empty.absurd(Hq.Inv(ev, False{}, u, Md.Cfg.end{x}), e)
    case Md.Cfg.bad{} e _:
      Empty.absurd(Hq.Inv(ev, False{}, u, Md.Cfg.bad{}), e)
