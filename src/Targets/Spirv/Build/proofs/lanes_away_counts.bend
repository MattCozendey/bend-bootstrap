# The first lane away has 1 to 24 entries when it is at the work of an offer
# ==========================================================================
#
# Its link 20 is the count that the variables have.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Model/shared/memory.bend as Mm
import ./lanes_away_task.bend as At
import ./lanes_away_words.bend as Aw
import ./lanes_now.bend as N
import ./lanes_sees.bend as Se
import ./lanes_state.bend as S

def Es() -> Data:
  List<&2, S.Entry>

def Full(+two: Nat, +us: Mm.Buffers) -> Data:
  Hp.Ex(Nat, n => Gc.And(S.Link.is(us, two, 20, Gr.U(1n+n)), Gc.Le(1n+n, 24n)))

def some(m: Maybe<&2, S.Own>) -> Data:
  match m:
    case None{}:
      Empty
    case Some{_}:
      Unit

def never(+w: S.Own, h: {Some{w} == None{} : Maybe<&2, S.Own>}) -> Empty:
  %h : some(_)
  Unit{}

def watched(+w: S.Own, +c: Ss.Call, +k: Nt.Wd, +es: Es(), +xs: List<&2, S.Noted>, +ys: N.Halfs(), +v: Mm.Buffers, +two: Nat, cs: S.Cells, +s: S.Space, +p: S.Space, +a: Mm.Buffers, +b: Mm.Buffers, kt: N.Notes.kept(ys, N.Task.count(Some{w}, es, xs), p, a, b), h: N.Task.words(Some{w}, c, k, es, xs, ys, v, two, cs, s)) -> Full(two, v):
  match cs kt h:
    case S.Cells{_, _, _, _} Tuple{_, +le} Tuple{_, Tuple{+l, _}}:
      (Nat.add(Nat.add(List.length(&2, S.Entry, es), List.length(&2, S.Noted, xs)), List.length(&2, N.Half, ys)), (l, le))

def goes(i: Maybe<&2, N.Far>, g: N.Prog, +w: S.Own, +c: Ss.Call, +es: Es(), +cs: S.Cells, +p: S.Space, +v: Mm.Buffers, h: N.Lane.goes.far(i, g, 0n, Some{w}, c, es, cs, p, v)) -> Full(N.Prog.two(g), v):
  match i g h:
    case None{} N.Prog{_, _, _, _, +two, _} Tuple{_, Tuple{_, Tuple{_, Tuple{+b, Tuple{+m, Tuple{+ks, Tuple{_, Tuple{_, Tuple{+k, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+xs, Tuple{+ys, Tuple{+t, Tuple{_, Tuple{_, Tuple{kt, Tuple{_, a}}}}}}}}}}}}}}}}}}}}:
      watched(w, c, k, es, xs, ys, v, two, Se.Cells.seen(cs, m, ks), p, p, b, t, kt, a)
    case Some{_} N.Prog{_, _, _, _, +two, _} Tuple{_, Tuple{_, Tuple{_, Tuple{+b, Tuple{+m, Tuple{+ks, Tuple{_, Tuple{_, Tuple{+k, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+xs, Tuple{+ys, Tuple{+t, Tuple{_, Tuple{_, Tuple{kt, Tuple{_, a}}}}}}}}}}}}}}}}}}}}}:
      watched(w, c, k, es, xs, ys, v, two, Se.Cells.seen(cs, m, ks), p, p, b, t, kt, a)

def comes(i: Maybe<&2, N.Far>, g: N.Prog, +w: S.Own, +c: Ss.Call, +es: Es(), +cs: S.Cells, +p: S.Space, +v: Mm.Buffers, h: N.Lane.comes.far(i, g, 0n, Some{w}, c, es, cs, p, v)) -> Full(N.Prog.two(g), v):
  match i g h:
    case _ N.Prog{_, _, _, _, +two, _} Tuple{Tuple{_, Tuple{+e, _}}, _}:
      Empty.absurd(Full(two, v), never(w, e))

def gathers(i: Maybe<&2, N.Far>, g: N.Prog, +w: S.Own, +c: Ss.Call, +es: Es(), +cs: S.Cells, +p: S.Space, +v: Mm.Buffers, h: N.Lane.gathers.far(i, g, 0n, Some{w}, c, es, cs, p, v)) -> Full(N.Prog.two(g), v):
  match i g h:
    case _ N.Prog{_, _, _, _, +two, _} Tuple{Tuple{_, +e}, _}:
      Empty.absurd(Full(two, v), never(w, e))

def lane(+i: Maybe<&2, N.Far>, +g: N.Prog, +w: S.Own, +c: Ss.Call, +es: Es(), +cs: S.Cells, +p: S.Space, +v: Mm.Buffers, h: Gc.Alt(N.Lane.goes.far(i, g, 0n, Some{w}, c, es, cs, p, v), Gc.Alt(N.Lane.comes.far(i, g, 0n, Some{w}, c, es, cs, p, v), N.Lane.gathers.far(i, g, 0n, Some{w}, c, es, cs, p, v)))) -> Full(N.Prog.two(g), v):
  match h:
    case Inl{a}:
      goes(i, g, w, c, es, cs, p, v, a)
    case Inr{Inl{a}}:
      comes(i, g, w, c, es, cs, p, v, a)
    case Inr{Inr{a}}:
      gathers(i, g, w, c, es, cs, p, v, a)

def seen(+two: Nat, +us: Mm.Buffers, +v: Mm.Buffers, +sm: Sw.Small(two), +vw: S.View.of(us, 0n, two, v), h: Full(two, v)) -> Full(two, us):
  match h:
    case Tuple{+n, Tuple{+l, +le}}:
      (n, (Aw.seen(two, us, v, 20n, 20, Gr.U(1n+n), sm, vw, {==}, l), le))

def task(+i: Maybe<&2, N.Far>, +g: N.Prog, +e: U32, +said: List<&2, Nat>, +cs: S.Cells, +us: Mm.Buffers, +w: S.Own, +c: Ss.Call, +es: Es(), +sm: Sw.Small(N.Prog.two(g)), h: N.Task.goes.far(i, g, e, said, cs, us, S.Task{Some{w}, S.Hand.runs{0n}, S.Point.call{c}, es})) -> Full(N.Prog.two(g), us):
  match h:
    case Tuple{_, Tuple{+v, Tuple{+vw, Tuple{_, Tuple{_, Tuple{+s, Tuple{_, ln}}}}}}}:
      seen(N.Prog.two(g), us, v, sm, vw, lane(i, g, w, c, es, cs, s, v, ln))

# LEMMA
def full(+i: Maybe<&2, N.Far>, +g: N.Prog, +e: U32, +said: List<&2, Nat>, +cs: S.Cells, +us: Mm.Buffers, +z: S.Task, +sm: Sw.Small(N.Prog.two(g)), h: At.Works(i, g, e, said, cs, us, z)) -> Full(N.Prog.two(g), us):
  match h:
    case Tuple{+w, Tuple{+c, Tuple{+es, Tuple{_, +go}}}}:
      task(i, g, e, said, cs, us, w, c, es, sm, go)
