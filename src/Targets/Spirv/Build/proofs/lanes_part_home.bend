# What a run leaves in the buffers
# ================================
#
# LEMMA home: along a way nobody writes the program, and control stays as long as it is. Behind its last step the two counts are true (Both of ./lanes_done_parts.bend), so all that Home of ./lanes_solo_call.bend asks is there again. For the calls in Turn.out.

import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/together_marks.bend as Mz
import ../../Machine/proofs/touched_there.bend as Th
import ../../Machine/proofs/touched_there.bend as Tt
import ../../Machine/proofs/writes.bend as W
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_done_parts.bend as Dp
import ./lanes_done_way.bend as Dw
import ./lanes_main.bend as Mn
import ./lanes_mark_turn.bend as Mt
import ./lanes_now.bend as N
import ./lanes_part_grow.bend as Pg
import ./lanes_part_join.bend as Pj
import ./lanes_solo_call.bend as Ca
import ./lanes_solo_serve.bend as Sve
import ./lanes_solo_turns.bend as Tn
import ./lanes_state.bend as S
import ./lanes_track.bend as Tr
import ./lanes_ways.bend as Wy

def Mu() -> Data:
  Maybe<&2, U32>

def Mbu() -> Data:
  Maybe<&2, Mm.Buffer>

def Stay(+v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Gc.And({Mm.Buffers.at(u, 3) == Mm.Buffers.at(v, 3) : Mbu()}, {W.Size(u, 0) == W.Size(v, 0) : Mu()})

def stay.trans(+v: Mm.Buffers, +u: Mm.Buffers, +w: Mm.Buffers, h: Stay(v, u), g: Stay(u, w)) -> Stay(v, w):
  (a, b) = h
  (c, d) = g
  (Equal.trans(Mbu(), Mm.Buffers.at(w, 3), Mm.Buffers.at(u, 3), Mm.Buffers.at(v, 3), c, a), Equal.trans(Mu(), W.Size(w, 0), W.Size(u, 0), W.Size(v, 0), d, b))

def bulk.size(+two: Nat, +vs: Tr.Vs(), +v: Mm.Buffers, +ws: Tr.Vs(), +u: Mm.Buffers, h: N.Bulk(two, vs, v, ws, u)) -> {W.Size(u, 0) == W.Size(v, 0) : Mu()}:
  (+xs, (+ys, (_, (_, (_, +run))))) = h
  Ca.size.of(v, u, 0, Th.sizes(G.Group.turn(), 0, 0, 0, List.append(&2, U32, vs, xs), v, Mz.Sizes(v), Me.St{List.append(&2, U32, ws, ys), u}, run, {==}))

def turn.size(+vs: Tr.Vs(), +v: Mm.Buffers, +ws: Tr.Vs(), +u: Mm.Buffers, +e: {Tn.Turn(vs, v) == Some{Me.St{ws, u}} : Tn.Mst()}) -> {W.Size(u, 0) == W.Size(v, 0) : Mu()}:
  Ca.size.of(v, u, 0, Tt.sizes(Ma.Turn(), 0, 0, 0, vs, v, Mz.Sizes(v), Me.St{ws, u}, e, {==}))

def step(a: Tr.Act, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, s: Tr.Step(a, two, d, v, d1, u, Nil{})) -> Stay(v, u):
  match a s:
    case Tr.Act.turn{} Tuple{+vs, Tuple{+ws, Tuple{_, Tuple{Tuple{_, +e}, _}}}}:
      (Ca.kept(vs, v, ws, u, e), turn.size(vs, v, ws, u, e))
    case Tr.Act.bulk{_, _} Tuple{_, Tuple{+vs, Tuple{+ws, Tuple{_, Tuple{+b, _}}}}}:
      (Mt.code.of(two, vs, v, ws, u, b), bulk.size(two, vs, v, ws, u, b))
    case Tr.Act.host{_} Tuple{_, +b}:
      (Pg.code(two, v, u, b), Pg.size0(two, v, u, b))

# LEMMA
def stays(as: Tr.Acts(), +old: Nat, +p: Dw.Part, +waits: Bool, +last: Bool, +d: S.Cpu, +v: Mm.Buffers, +e: S.Cpu, +y: Mm.Buffers, h: Pj.Ran(as, old, p, waits, last, d, v, e, y)) -> Stay(v, y):
  match as h:
    case Nil{} Tuple{_, Tuple{+ey, _}}:
      %Equal.sym(Mm.Buffers, y, v, ey) : Stay(v, _)
      ({==}, {==})
    case Con{+a, +rest} Tuple{+d1, Tuple{+u, Tuple{+b, Tuple{Tuple{Tuple{s, _}, _}, more}}}}:
      stay.trans(v, u, y, step(a, Dw.Part.two(p), d, v, d1, u, s), stays(rest, Nat.sub(old, 1n), p, b, last, d1, u, e, y, more))

def Counts(+waits: Bool, +v: Mm.Buffers) -> Data:
  Bool.pick(Data, waits, Unit, Dp.Both(v))

def counts(as: Tr.Acts(), +old: Nat, +p: Dw.Part, +waits: Bool, +last: Bool, +d: S.Cpu, +v: Mm.Buffers, +e: S.Cpu, +y: Mm.Buffers, h: Pj.Ran(as, old, p, waits, last, d, v, e, y), c: Counts(waits, v)) -> Counts(last, y):
  match as h c:
    case Nil{} Tuple{_, Tuple{+ey, +el}} c0:
      %Equal.sym(Mm.Buffers, y, v, ey) : Counts(last, _)
      (%Equal.sym(Bool, last, waits, el) : Counts(_, v); c0)
    case Con{+a, +rest} Tuple{+d1, Tuple{+u, Tuple{+b, Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, k}}}}, more}}}} _:
      counts(rest, Nat.sub(old, 1n), p, b, last, d1, u, e, y, more, k)

# LEMMA
def both(+as: Tr.Acts(), +old: Nat, +p: Dw.Part, +last: Bool, +d: S.Cpu, +v: Mm.Buffers, +e: S.Cpu, +y: Mm.Buffers, +h: Pj.Ran(as, old, p, False{}, last, d, v, e, y), +f: {last == False{} : Bool}, c: Dp.Both(v)) -> Dp.Both(y):
  %f : Counts(_, y)
  counts(as, old, p, False{}, last, d, v, e, y, h, c)

def pages.one(+y: Mm.Buffers, h: N.Counted(y)) -> Mn.Whole(y, 1):
  (_, (+n, (_, (s, (_, (+q, ((l, +e), _))))))) = h
  Sve.whole(y, 1, q, (l, (%e : {W.Size(y, 1) == Some{_} : Mu()}; s)))

def pages.two(+y: Mm.Buffers, h: Wy.Count.true(y, 38, 2)) -> Mn.Whole(y, 2):
  (+q, (_, g)) = h
  Sve.whole(y, 2, q, g)

def home.at(+g: N.Prog, +fx: Ss.Fix, +v: Mm.Buffers, +y: Mm.Buffers, s: Stay(v, y), b: Dp.Both(y), h: Ca.Home(g, fx, v)) -> Ca.Home(g, fx, y):
  (+e3, e0) = s
  (b1, b2) = b
  (co, (z, _)) = h
  (Ca.there(g, fx, v, y, e3, co), (Equal.trans(Mu(), W.Size(y, 0), W.Size(v, 0), Some{Gr.U(Sl.Slice.size(N.Prog.two(g)))}, e0, z), (pages.one(y, b1), pages.two(y, b2))))

# LEMMA
def home(+g: N.Prog, +fx: Ss.Fix, +as: Tr.Acts(), +old: Nat, +p: Dw.Part, +last: Bool, +d: S.Cpu, +v: Mm.Buffers, +e: S.Cpu, +y: Mm.Buffers, +h: Pj.Ran(as, old, p, False{}, last, d, v, e, y), +f: {last == False{} : Bool}, +c: Dp.Both(v), x: Ca.Home(g, fx, v)) -> Ca.Home(g, fx, y):
  home.at(g, fx, v, y, stays(as, old, p, False{}, last, d, v, e, y, h), both(as, old, p, last, d, v, e, y, h, f, c), x)
