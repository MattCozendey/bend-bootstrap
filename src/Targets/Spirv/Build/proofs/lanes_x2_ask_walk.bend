# The walk of the first lane alone, with other words of the host
# ==============================================================
#
# LEMMA goes: Goes of ./lanes_solo_call.bend also goes from and to buffers where the words 1 and 46 to 49 have other values: a turn by LEMMA step of ./lanes_x2_ask_step.bend, an answer by LEMMA host of ./lanes_x2_ask_answer.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_boots.bend as B
import ./lanes_boots_act.bend as A
import ./lanes_track.bend as Tr
import ./lanes_solo_call.bend as Ca
import ./lanes_x2_ask_step.bend as Xs
import ./lanes_x2_ask_answer.bend as Xa

def turn(+a: U32, +b: U32, +c: U32, +d: U32, +e: U32, +k: Nat, +la: Bool, +g: N.Prog, +vs: B.Vars(), +v: Mm.Buffers, +z: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), +aa: Bool, +y: S.Cpu, +ws: B.Vars(), +u: Mm.Buffers, +gs: N.Halfs(), +f: A.Fits(N.Prog.two(g)), fr: Tr.From(N.Prog.two(g), vs, y), x: Xs.Done(g, vs, v, ws, u), q: {hs == List.append(&2, N.Half, N.Turn.half(ws, u), gs) : N.Halfs()},
  r: Ca.Goes.go(k, False{}, la, g, ws, Xs.V(a, b, c, d, e, u), z, Xs.V(a, b, c, d, e, w), gs)) -> Ca.Goes.go(1n+k, aa, la, g, vs, Xs.V(a, b, c, d, e, v), z, Xs.V(a, b, c, d, e, w), hs):
  (+fu, (_, +t)) = fr
  Inl{(ws, (Xs.V(a, b, c, d, e, u), (gs, (Xs.step(a, b, c, d, e, g, vs, v, ws, u, f, fu, t, x), ((%Equal.sym(N.Halfs(), N.Turn.half(ws, Xs.V(a, b, c, d, e, u)), N.Turn.half(ws, u), Xs.half(a, b, c, d, e, ws, u)) : {hs == List.append(&2, N.Half, _, gs) : N.Halfs()}; q), r)))))}

# y: the machine at v
def goes.go(j: Nat, +a: U32, +b: U32, +c: U32, +d: U32, +e: U32, +aa: Bool, +la: Bool, +g: N.Prog, +vs: B.Vars(), +y: S.Cpu, +v: Mm.Buffers, +z: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), +f: A.Fits(N.Prog.two(g)), +fr: Tr.From(N.Prog.two(g), vs, y), h: Ca.Goes.go(j, aa, la, g, vs, v, z, w, hs)) ->
  Ca.Goes.go(j, aa, la, g, vs, Xs.V(a, b, c, d, e, v), z, Xs.V(a, b, c, d, e, w), hs):
  match j h:
    case 0n Tuple{o, Tuple{q, x}}:
      (o, (Equal.cong(Mm.Buffers, Mm.Buffers, m => Xs.V(a, b, c, d, e, m), w, v, q), x))
    case 1n+(+k) Inl{Tuple{+ws, Tuple{+u, Tuple{+gs, Tuple{Tuple{+un, Tuple{Tuple{+t, +r}, +ins}}, Tuple{+q, rest}}}}}}:
      turn(a, b, c, d, e, k, la, g, vs, v, z, w, hs, aa, y, ws, u, gs, f, fr, (un, ((t, r), ins)), q, Tr.there(Ca.Goes.go(k, False{}, la, g, ws, Xs.V(a, b, c, d, e, u), z, Xs.V(a, b, c, d, e, w), gs), ws, u, Tr.turn.full(N.Prog.two(g), vs, v, ws, u, y, fr, r), +y1 => +c1 =>
        goes.go(k, a, b, c, d, e, False{}, la, g, ws, y1, u, z, w, gs, f, Tr.from.turn(N.Prog.two(g), vs, v, ws, u, y, y1, c1, fr, r), rest)))
    case 1n+(+k) Inr{Tuple{+u, Tuple{+n, Tuple{x, rest}}}}:
      Inr{(Xs.V(a, b, c, d, e, u), (n, (Xa.host(a, b, c, d, e, g, aa, v, u, n, x), goes.go(k, a, b, c, d, e, n, la, g, vs, y, u, z, w, hs, f, fr, rest))))}

# LEMMA
def goes(+a: U32, +b: U32, +c: U32, +d: U32, +e: U32, +j: Nat, +g: N.Prog, +x0: S.Cpu, +u: Mm.Buffers, +z: S.Cpu, +v: Mm.Buffers, +la: Bool, +hs: N.Halfs(), +f: A.Fits(N.Prog.two(g)), h: Ca.Goes(j, g, x0, u, z, v, la, hs)) -> Ca.Goes(j, g, x0, Xs.V(a, b, c, d, e, u), z, Xs.V(a, b, c, d, e, v), la, hs):
  goes.go(j, a, b, c, d, e, False{}, la, g, S.Cpu.vars(x0, Gr.U(N.Prog.two(g))), x0, u, z, v, hs, f, Tr.from.start(N.Prog.two(g), x0), h)
