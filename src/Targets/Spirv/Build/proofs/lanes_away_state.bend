# The state while the first lane is away from its place
# =====================================================
#
# For the way `away` of ./lanes_lane.bend: the lane 0, and the link At.park is not 0. LEMMA parked: before its turn the lanes go on (Mid.on), the program is parked, and the mode is the one of many lanes.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_next_call.bend as Nc
import ./lanes_place_state.bend as Ps
import ./lanes_away_words.bend as Aw

def Ts() -> Data:
  List<&2, S.Task>

def Ids() -> Data:
  List<&2, Nat>

def Es() -> Data:
  List<&2, S.Entry>

# the task of the program
def Root(+pt: S.Point, +es: Es()) -> S.Task:
  S.Task{None{}, S.Hand.parks{}, pt, es}

# the program is parked, and rest are the other tasks
def Heads(ts: Ts(), +g: N.Prog, +said: Ids(), +cs: S.Cells, +us: Mm.Buffers, +m: U32) -> Data:
  Hp.Ex(S.Point, pt => Hp.Ex(Es(), es => Hp.Ex(Ts(), rest => Gc.And({ts == Con{Root(pt, es), rest} : Ts()}, Gc.And(N.Task.parks(g, said, cs, us, Root(pt, es)), {m == G.Mode.many() : U32})))))

# The link At.park of the first lane says 0 when the program runs
# ---------------------------------------------------------------

def Place(+us: Mm.Buffers, +two: Nat) -> Type:
  S.Link.is(us, two, G.At.park(), 0) -> Empty

def goes(+ix: Maybe<&2, N.Far>, +g: N.Prog, +e: U32, pt: S.Point, +es: Es(), +said: Ids(), +cs: S.Cells, +us: Mm.Buffers, +sm: Sw.Small(N.Prog.two(g)), no: Place(us, N.Prog.two(g)), h: N.Task.goes.far(ix, g, e, said, cs, us, S.Task{None{}, S.Hand.runs{0n}, pt, es})) -> Empty:
  match pt h:
    case S.Point.call{+c} Tuple{_, Tuple{+v, Tuple{+vw, Tuple{_, Tuple{Tuple{_, Tuple{+pk, _}}, _}}}}}:
      no(Aw.seen(N.Prog.two(g), us, v, 119n, G.At.park(), 0, sm, vw, {==}, pk))
    case S.Point.waits{+a1, +a2, +a3, +a4} a:
      a

def runs(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +pt: S.Point, +es: Es(), +said: Ids(), +cs: S.Cells, +us: Mm.Buffers, +sm: Sw.Small(N.Prog.two(g)), no: Place(us, N.Prog.two(g)), h: N.Task.now.far(ix, N.Turn{g, q, s, r, e, w}, 0n, said, cs, us, S.Task{None{}, S.Hand.runs{0n}, pt, es})) -> Empty:
  match h:
    case Inl{a}:
      goes(ix, g, e, pt, es, said, cs, us, sm, no, a)
    case Inr{Inl{a}}:
      a
    case Inr{Inr{Inl{a}}}:
      a
    case Inr{Inr{Inr{Inl{a}}}}:
      a
    case Inr{Inr{Inr{Inr{Inl{Tuple{a, _}}}}}}:
      a
    case Inr{Inr{Inr{Inr{Inr{a}}}}}:
      a

def parks(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +pt: S.Point, +es: Es(), +said: Ids(), +cs: S.Cells, +us: Mm.Buffers, h: N.Task.now.far(ix, N.Turn{g, q, s, r, e, w}, 0n, said, cs, us, Root(pt, es))) -> N.Task.parks(g, said, cs, us, Root(pt, es)):
  match h:
    case Inl{a}:
      Empty.absurd(N.Task.parks(g, said, cs, us, Root(pt, es)), a)
    case Inr{Inl{a}}:
      Empty.absurd(N.Task.parks(g, said, cs, us, Root(pt, es)), a)
    case Inr{Inr{Inl{a}}}:
      Empty.absurd(N.Task.parks(g, said, cs, us, Root(pt, es)), a)
    case Inr{Inr{Inr{Inl{a}}}}:
      Empty.absurd(N.Task.parks(g, said, cs, us, Root(pt, es)), a)
    case Inr{Inr{Inr{Inr{Inl{Tuple{a, _}}}}}}:
      Empty.absurd(N.Task.parks(g, said, cs, us, Root(pt, es)), a)
    case Inr{Inr{Inr{Inr{Inr{a}}}}}:
      a

# the program alone would run, and not be parked
def many(rest: Ts(), es: Es(), +pt: S.Point, +m: U32, h: Gc.Alt({m == G.Mode.many() : U32}, Gc.And(S.Tasks.are_one(Con{Root(pt, es), rest}), S.Yes(S.Nats.has(S.Tasks.lanes(Con{Root(pt, es), rest}), 0n))))) -> {m == G.Mode.many() : U32}:
  match rest es h:
    case _ _ Inl{+e}:
      e
    case Nil{} Nil{} Inr{Tuple{_, a}}:
      K.ff({m == G.Mode.many() : U32}, a)
    case Nil{} Con{_, _} Inr{Tuple{a, _}}:
      Empty.absurd({m == G.Mode.many() : U32}, a)
    case Con{_, _} Nil{} Inr{Tuple{a, _}}:
      Empty.absurd({m == G.Mode.many() : U32}, a)
    case Con{_, _} Con{_, _} Inr{Tuple{a, _}}:
      Empty.absurd({m == G.Mode.many() : U32}, a)

def head(ts: Ts(), +ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +said: Ids(), +cs: S.Cells, +us: Mm.Buffers, +m: U32, +sm: Sw.Small(N.Prog.two(g)), no: Place(us, N.Prog.two(g)), ld: S.Tasks.lead(ts), md: Gc.Alt({m == G.Mode.many() : U32}, Gc.And(S.Tasks.are_one(ts), S.Yes(S.Nats.has(S.Tasks.lanes(ts), 0n)))),
  h: N.Tasks.now.far(ix, ts, N.Turn{g, q, s, r, e, w}, 0n, said, cs, us)) -> Heads(ts, g, said, cs, us, m):
  match ts ld md h:
    case Nil{} a _ _:
      Empty.absurd(Heads(Nil{}, g, said, cs, us, m), a)
    case Con{S.Task{None{}, S.Hand.runs{+l}, +pt, +es}, +rest} +e0 _ Tuple{a, _}:
      Empty.absurd(Heads(Con{S.Task{None{}, S.Hand.runs{l}, pt, es}, rest}, g, said, cs, us, m), runs(ix, g, q, s, r, e, w, pt, es, said, cs, us, sm, no, (%e0 : N.Task.now.far(ix, N.Turn{g, q, s, r, e, w}, 0n, said, cs, us, S.Task{None{}, S.Hand.runs{_}, pt, es}); a)))
    case Con{S.Task{None{}, S.Hand.parks{}, +pt, +es}, +rest} _ md0 Tuple{a, _}:
      (pt, (es, (rest, ({==}, (parks(ix, g, q, s, r, e, w, pt, es, said, cs, us, a), many(rest, es, pt, m, md0))))))
    case Con{S.Task{None{}, S.Hand.leaves{+l}, +pt, +es}, +rest} a _ _:
      Empty.absurd(Heads(Con{S.Task{None{}, S.Hand.leaves{l}, pt, es}, rest}, g, said, cs, us, m), a)
    case Con{S.Task{None{}, S.Hand.left{}, +pt, +es}, +rest} a _ _:
      Empty.absurd(Heads(Con{S.Task{None{}, S.Hand.left{}, pt, es}, rest}, g, said, cs, us, m), a)
    case Con{S.Task{Some{+o}, +hd, +pt, +es}, +rest} a _ _:
      Empty.absurd(Heads(Con{S.Task{Some{o}, hd, pt, es}, rest}, g, said, cs, us, m), a)

# The three states
# ----------------

# Mid.on of ./lanes_now.bend, and the program is parked
def Parked(+ix: Maybe<&2, N.Far>, t: N.Turn, +w0: Nat, +a: S.All, +us: Mm.Buffers) -> Data:
  match t:
    case N.Turn{+g, +q, +s, +r, +e, +w}:
      Hp.Ex(S.Cells, cs => Hp.Ex(U32, m => Hp.Ex(U32, p => Hp.Ex(U32, k => Hp.Ex(U32, c => Gc.And(Heads(N.All.tasks(a), g, S.Said.ids(N.All.said(a)), cs, us, m), Gc.And(N.Body.far(ix, N.Turn{g, q, s, r, e, w}, 0n, a, cs, us, m, p, k, c),
        Gc.And(Gc.And(N.Read.now(N.Turn{g, q, s, r, e, w}, 0n, w0, N.All.tasks(a), us), Gc.And(N.Deal.now(N.Turn{g, q, s, r, e, w}, 0n, w0, N.All.tasks(a), cs, us), Gc.And(N.Heard.pages(0n, w0, w, us, N.Prog.two(g), N.Other(r), e, cs, p, k, c), N.Read.pieces(us, N.Prog.two(g), N.Other(r), p, k, c, cs)))), N.Banks.now(us, N.Prog.two(g), r, 0n, w)))))))))

def body.head(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +a: S.All, +cs: S.Cells, +us: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32, +sm: Sw.Small(N.Prog.two(g)), no: Place(us, N.Prog.two(g)), h: N.Body.far(ix, N.Turn{g, q, s, r, e, w}, 0n, a, cs, us, m, p, k, c)) -> Heads(N.All.tasks(a), g, S.Said.ids(N.All.said(a)), cs, us, m):
  match h:
    case Tuple{Tuple{Tuple{_, Tuple{_, oc}}, Tuple{tn, _}}, Tuple{_, Tuple{Tuple{md, _}, _}}}:
      head(N.All.tasks(a), ix, g, q, s, r, e, w, S.Said.ids(N.All.said(a)), cs, us, m, sm, no, Ps.lead(a, oc), Ps.mode.fst(us, N.Prog.two(g), r, e, N.All.tasks(a), 0n, m, md), tn)

def on(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +a: S.All, +us: Mm.Buffers, +sm: Sw.Small(N.Prog.two(g)), no: Place(us, N.Prog.two(g)), h: N.Mid.on.far(ix, N.Turn{g, q, s, r, e, w}, 0n, w0, a, us)) -> Parked(ix, N.Turn{g, q, s, r, e, w}, w0, a, us):
  match h:
    case Tuple{+cs, Tuple{+m, Tuple{+p, Tuple{+k, Tuple{+c, Tuple{+b, Tuple{+rd, Tuple{_, +bk}}}}}}}}:
      (cs, (m, (p, (k, (c, (body.head(ix, g, q, s, r, e, w, a, cs, us, m, p, k, c, sm, no, b), (b, (rd, bk))))))))

def stop(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +a: S.All, +us: Mm.Buffers, +sm: Sw.Small(N.Prog.two(g)), no: Place(us, N.Prog.two(g)), h: N.Mid.stop.far(ix, N.Turn{g, q, s, r, e, w}, 0n, w0, a, us)) -> Empty:
  match h:
    case Tuple{Tuple{Tuple{+c, Tuple{+ck, Tuple{_, Tuple{+v, Tuple{+vw, x}}}}}, _}, _}:
      no(Aw.seen(N.Prog.two(g), us, v, 119n, G.At.park(), 0, sm, vw, {==}, K.p2.fst(S.Link.is(v, N.Prog.two(g), G.At.park(), 0), S.Link.is(v, N.Prog.two(g), 44, 0), Ps.halts(ix, g, q, c, ck, v, x))))

def three(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +a: S.All, +us: Mm.Buffers, +sm: Sw.Small(N.Prog.two(g)), no: Place(us, N.Prog.two(g)), h: Gc.Alt(N.Mid.on.far(ix, N.Turn{g, q, s, r, e, w}, 0n, w0, a, us), Gc.Alt(N.Mid.off.far(ix, N.Turn{g, q, s, r, e, w}, 0n, w0, a, us), N.Mid.stop.far(ix, N.Turn{g, q, s, r, e, w}, 0n, w0, a, us)))) -> Parked(ix, N.Turn{g, q, s, r, e, w}, w0, a, us):
  match h:
    case Inl{b}:
      on(ix, g, q, s, r, e, w, w0, a, us, sm, no, b)
    case Inr{Inl{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{b, _}}}}}}}:
      K.ff(Parked(ix, N.Turn{g, q, s, r, e, w}, w0, a, us), b)
    case Inr{Inr{b}}:
      Empty.absurd(Parked(ix, N.Turn{g, q, s, r, e, w}, w0, a, us), stop(ix, g, q, s, r, e, w, w0, a, us, sm, no, b))

# LEMMA
def parked(+ix: Maybe<&2, N.Far>, t: N.Turn, +w0: Nat, +a: S.All, +us: Mm.Buffers, +sm: Sw.Small(N.Turn.two(t)), no: Place(us, N.Turn.two(t)), h: N.Within.far(ix, t, 0n, w0, a, us)) -> Parked(ix, t, w0, a, us):
  match t sm no h:
    case N.Turn{+g, +q, +s, +r, +e, +w} +sm no Tuple{Tuple{b, _}, _}:
      three(ix, g, q, s, r, e, w, w0, a, us, sm, no, b)
