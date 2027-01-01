# A schedule of a part is one of a way
# ====================================
#
# For the calls in Turn.out. Came of ./lanes_part_join.bend gives what Ways.hops.law of ./lanes_hops.bend asks of the steps that the lane made since the start of a function. LEMMAS: track, hosted, gives.

import Base
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ./lanes_done_way.bend as Dw
import ./lanes_follow.bend as Fo
import ./lanes_now.bend as N
import ./lanes_part_join.bend as Pj
import ./lanes_part_step.bend as Ps
import ./lanes_part_way.bend as Pw
import ./lanes_says.bend as Sy
import ./lanes_state.bend as S
import ./lanes_track.bend as Tr
import ./lanes_ways.bend as Wy

def Tracked(+as: Tr.Acts(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +e: S.Cpu, +y: Mm.Buffers) -> Data:
  Hp.Ex(N.Halfs(), hs => Tr.Track(as, two, d, v, e, y, hs))

def track.con(+a: Tr.Act, +rest: Tr.Acts(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +e: S.Cpu, +y: Mm.Buffers, s: Hp.Ex(N.Halfs(), gs => Tr.Step(a, two, d, v, d1, u, gs)), h: Tracked(rest, two, d1, u, e, y)) -> Tracked(Con{a, rest}, two, d, v, e, y):
  (+gs, t) = s
  (+ks, k) = h
  (List.append(&2, N.Half, gs, ks), (d1, (u, (gs, (ks, (t, ({==}, k)))))))

# LEMMA
def track(as: Tr.Acts(), +p: Dw.Part, +waits: Bool, +last: Bool, +d: S.Cpu, +v: Mm.Buffers, +e: S.Cpu, +y: Mm.Buffers, h: Pj.Came(as, p, waits, last, d, v, e, y)) -> Tracked(as, Dw.Part.two(p), d, v, e, y):
  match as h:
    case Nil{} Tuple{a, Tuple{b, _}}:
      (Nil{}, (a, (b, {==})))
    case Con{+a, +rest} Tuple{+d1, Tuple{+u, Tuple{+b, Tuple{Tuple{s, _}, k}}}}:
      track.con(a, rest, Dw.Part.two(p), d, v, d1, u, e, y, s, track(rest, p, b, last, d1, u, e, y, k))

def turn.false(+waits: Bool, +v: Mm.Buffers, +u: Mm.Buffers, +b: Bool, +rest: Tr.Acts(), +two: Nat, +d1: S.Cpu, w: Sy.Waits(Tr.Act.turn{}, waits, v, u, b), h: Sy.Hosted(rest, b, 0n, two, d1, u)) -> Sy.Hosted(rest, False{}, 0n, two, d1, u):
  %w : Sy.Hosted(rest, _, 0n, two, d1, u)
  h

def hosted.turn(+rest: Tr.Acts(), +two: Nat, +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, s: Hp.Ex(N.Halfs(), gs => Tr.Step(Tr.Act.turn{}, two, d, v, d1, u, gs)), h: Sy.Hosted(rest, False{}, 0n, two, d1, u)) -> Sy.Hosted(Con{Tr.Act.turn{}, rest}, waits, 0n, two, d, v):
  (+gs, t) = s
  (d1, (u, (gs, ((t, Unit{}), h))))

def hosted.bulk(+d3: S.Cpu, +w: Mm.Buffers, +rest: Tr.Acts(), +two: Nat, +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, o: Gc.And({d1 == d3 : S.Cpu}, {u == w : Mm.Buffers}), k: Fo.Stays(v, d, d1), h: Sy.Hosted(rest, False{}, 0n, two, d1, u)) -> Sy.Hosted(Con{Tr.Act.bulk{d3, w}, rest}, waits, 0n, two, d, v):
  (+x, +z) = o
  ((%x : Fo.Stays(v, d, _); k), (%x : Sy.Hosted(rest, False{}, 0n, two, _, w); (%z : Sy.Hosted(rest, False{}, 0n, two, d1, _); h)))

def hosted.host(+w: Mm.Buffers, +rest: Tr.Acts(), +two: Nat, +waits: Bool, +b: Bool, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, o: Gc.And({d1 == d : S.Cpu}, {u == w : Mm.Buffers}), n: N.Break.next(waits, v, u, b), k: Gc.And(Fo.Answers(True{}, Gr.U(N.Pages.most()), v, w), N.Served.low(v, w)), h: Sy.Hosted(rest, b, 0n, two, d1, u)) ->
  Sy.Hosted(Con{Tr.Act.host{w}, rest}, waits, 0n, two, d, v):
  (+x, +z) = o
  (b, (((%z : N.Break.next(waits, v, _, b); n), k), (%x : Sy.Hosted(rest, b, 0n, two, _, w); (%z : Sy.Hosted(rest, b, 0n, two, d1, _); h))))

def where.bulk(+d3: S.Cpu, +w: Mm.Buffers, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, s: Hp.Ex(N.Halfs(), gs => Tr.Step(Tr.Act.bulk{d3, w}, two, d, v, d1, u, gs))) -> Gc.And({d1 == d3 : S.Cpu}, {u == w : Mm.Buffers}):
  (+gs, t) = s
  Pw.bulk.to(d3, w, two, d, v, d1, u, gs, t)

def where.host(+w: Mm.Buffers, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, s: Hp.Ex(N.Halfs(), gs => Tr.Step(Tr.Act.host{w}, two, d, v, d1, u, gs))) -> Gc.And({d1 == d : S.Cpu}, {u == w : Mm.Buffers}):
  (+gs, t) = s
  Pw.host.to(w, two, d, v, d1, u, gs, t)

# LEMMA
def hosted(as: Tr.Acts(), +p: Dw.Part, +waits: Bool, +last: Bool, +d: S.Cpu, +v: Mm.Buffers, +e: S.Cpu, +y: Mm.Buffers, h: Pj.Came(as, p, waits, last, d, v, e, y)) -> Sy.Hosted(as, waits, 0n, Dw.Part.two(p), d, v):
  match as h:
    case Nil{} _:
      Unit{}
    case Con{Tr.Act.turn{}, +rest} Tuple{+d1, Tuple{+u, Tuple{+b, Tuple{Tuple{s, Tuple{w, _}}, k}}}}:
      hosted.turn(rest, Dw.Part.two(p), waits, d, v, d1, u, s, turn.false(waits, v, u, b, rest, Dw.Part.two(p), d1, w, hosted(rest, p, b, last, d1, u, e, y, k)))
    case Con{Tr.Act.bulk{+d3, +w}, +rest} Tuple{+d1, Tuple{+u, Tuple{+b, Tuple{Tuple{s, Tuple{n, x}}, k}}}}:
      hosted.bulk(d3, w, rest, Dw.Part.two(p), waits, d, v, d1, u, where.bulk(d3, w, Dw.Part.two(p), d, v, d1, u, s), x, turn.false(waits, v, u, b, rest, Dw.Part.two(p), d1, n, hosted(rest, p, b, last, d1, u, e, y, k)))
    case Con{Tr.Act.host{+w}, +rest} Tuple{+d1, Tuple{+u, Tuple{+b, Tuple{Tuple{s, Tuple{n, x}}, k}}}}:
      hosted.host(w, rest, Dw.Part.two(p), waits, b, d, v, d1, u, where.host(w, Dw.Part.two(p), d, v, d1, u, s), n, Ps.extra.of(p, d, v, d1, w, x), hosted(rest, p, b, last, d1, u, e, y, k))

# A free driver
# -------------

def fills.of(fr: Bool, +p0: Bool, +most: U32, +w0: Bool, +g: N.Prog, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +w: Mm.Buffers, +e: {fr == True{} : Bool}, h: Dw.Extra(Tr.Act.host{w}, Dw.Part{p0, fr, most, w0, g}, d, v, d1)) -> Wy.Fills(most, v, w):
  match fr e h:
    case True{} _ Tuple{_, k}:
      k
    case False{} e0 _:
      K.ff(Wy.Fills(most, v, w), e0)

def gives.turn(+rest: Tr.Acts(), +most: U32, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, s: Hp.Ex(N.Halfs(), gs => Tr.Step(Tr.Act.turn{}, two, d, v, d1, u, gs)), h: Wy.Gives(rest, most, two, d1, u)) -> Wy.Gives(Con{Tr.Act.turn{}, rest}, most, two, d, v):
  (+gs, t) = s
  (d1, (u, (gs, (t, h))))

def gives.at(+rest: Tr.Acts(), +most: U32, +two: Nat, +d3: S.Cpu, +w: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, o: Gc.And({d1 == d3 : S.Cpu}, {u == w : Mm.Buffers}), h: Wy.Gives(rest, most, two, d1, u)) -> Wy.Gives(rest, most, two, d3, w):
  (+x, +z) = o
  %x : Wy.Gives(rest, most, two, _, w)
  %z : Wy.Gives(rest, most, two, d1, _)
  h

# LEMMA
def gives(as: Tr.Acts(), +call: Bool, +most: U32, +w0: Bool, +g: N.Prog, +waits: Bool, +last: Bool, +d: S.Cpu, +v: Mm.Buffers, +e: S.Cpu, +y: Mm.Buffers, h: Pj.Came(as, Dw.Part{call, True{}, most, w0, g}, waits, last, d, v, e, y)) -> Wy.Gives(as, most, N.Prog.two(g), d, v):
  match as h:
    case Nil{} _:
      Unit{}
    case Con{Tr.Act.turn{}, +rest} Tuple{+d1, Tuple{+u, Tuple{+b, Tuple{Tuple{s, _}, k}}}}:
      gives.turn(rest, most, N.Prog.two(g), d, v, d1, u, s, gives(rest, call, most, w0, g, b, last, d1, u, e, y, k))
    case Con{Tr.Act.bulk{+d3, +w}, +rest} Tuple{+d1, Tuple{+u, Tuple{+b, Tuple{Tuple{s, _}, k}}}}:
      gives.at(rest, most, N.Prog.two(g), d3, w, d1, u, where.bulk(d3, w, N.Prog.two(g), d, v, d1, u, s), gives(rest, call, most, w0, g, b, last, d1, u, e, y, k))
    case Con{Tr.Act.host{+w}, +rest} Tuple{+d1, Tuple{+u, Tuple{+b, Tuple{Tuple{s, Tuple{_, x}}, k}}}}:
      (fills.of(True{}, call, most, w0, g, d, v, d1, w, {==}, x), gives.at(rest, most, N.Prog.two(g), d, w, d1, u, where.host(w, N.Prog.two(g), d, v, d1, u, s), gives(rest, call, most, w0, g, b, last, d1, u, e, y, k)))
