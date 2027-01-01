# The turns since a call, one turn longer
# =======================================
#
# Since of lanes_now.bend is a walk that stays in its call: it comes to no function of the program. LEMMA within: it is a walk. LEMMAS start, more: how it gets one turn longer.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../shared/place.bend as Pl
import ../../Link/impl.bend as Lk
import ../../Link/proofs/rel.bend as Lr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/group_turn.bend as Gt
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_walk_more.bend as W

# They are a walk
# ---------------

# LEMMA
def within(j: Nat, +a: Bool, +la: Bool, +l: Nat, +g: N.Prog, +vs: W.Vars(), +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), h: N.Within.go(j, a, la, l, g, vs, v, d, w, hs)) -> N.Walk.go(j, a, la, N.Prog.two(g), vs, v, d, w, hs):
  match j h:
    case 0n h0:
      h0
    case 1n+(+k) Inl{Tuple{+ws, Tuple{+u, Tuple{+gs, Tuple{Tuple{r, _}, Tuple{e, rest}}}}}}:
      Inl{(ws, (u, (gs, (r, (e, within(k, False{}, la, l, g, ws, u, d, w, gs, rest))))))}
    case 1n+(+k) Inr{Inl{Tuple{+ws, Tuple{+u, Tuple{Tuple{b, _}, rest}}}}}:
      Inr{Inl{(ws, (u, (b, within(k, False{}, la, l, g, ws, u, d, w, hs, rest))))}}
    case 1n+(+k) Inr{Inr{Tuple{+u, Tuple{+a2, Tuple{Tuple{b, Tuple{e, _}}, rest}}}}}:
      Inr{Inr{(u, (a2, ((b, e), within(k, a2, la, l, g, vs, u, d, w, hs, rest))))}}

# One turn longer
# ---------------

# no turn yet
def start(+l: Nat, +g: N.Prog, +c: S.Cpu, +v: Mm.Buffers, h: S.Vars.cpu(S.Cpu.vars(c, Gr.U(N.Prog.two(g))), c)) -> N.Since(0n, l, g, c, v, c, v, False{}, Nil{}):
  ({==}, ({==}, (h, {==})))

def Tw(+g: N.Prog) -> Nat:
  N.Prog.two(g)

# as More of lanes_walk_more.bend, and the turn is none at which a helper gives up
def More.some(+l: Nat, +two: U32, +d: S.Cpu, +w: Mm.Buffers, +d2: S.Cpu, +w2: Mm.Buffers, +gs: N.Halfs()) -> Type:
  @+us: W.Vars() -> @+fu: Gt.Full(us) -> @b: S.Vars.cpu(us, d) -> @+tu: W.Two.is(us, two) -> Hp.Ex(W.Vars(), ws => Gc.And(W.Turns.to(us, w, ws, w2), Gc.And(S.Vars.cpu(ws, d2), Gc.And({N.Turn.half(ws, w2) == gs : N.Halfs()}, N.Poor(l, ws, w2)))))

def more.last(+a: Bool, +l: Nat, +g: N.Prog, +vs: W.Vars(), +v: Mm.Buffers, +q: Gc.And(S.Control.is(v, 0, 0), N.Turn.may(Tw(g), vs, v)), +d2: S.Cpu, +w2: Mm.Buffers, +gs: N.Halfs(), +o: N.Rests(g, d2, w2),
  h: Hp.Ex(W.Vars(), ws => Gc.And(W.Turns.to(vs, v, ws, w2), Gc.And(S.Vars.cpu(ws, d2), Gc.And({N.Turn.half(ws, w2) == gs : N.Halfs()}, N.Poor(l, ws, w2)))))) -> N.Within.go(1n, a, False{}, l, g, vs, v, d2, w2, gs):
  (+ws, h1) = h
  (r, h2) = h1
  (+c, h3) = h2
  (+e, po) = h3
  Inl{(ws, (w2, (Nil{}, (((q, r), (po, (d2, (c, o)))), (Equal.trans(N.Halfs(), gs, N.Turn.half(ws, w2), List.append(&2, N.Half, N.Turn.half(ws, w2), Nil{}), Equal.sym(N.Halfs(), N.Turn.half(ws, w2), gs, e), W.app.nil(N.Turn.half(ws, w2))), ({==}, ({==}, (c, {==}))))))))}

# LEMMA. The turn comes to no function of the program: it may have a fork, whatever there was before
def more.within(j: Nat, +a: Bool, +la: Bool, +l: Nat, +g: N.Prog, +two: U32, +vs: W.Vars(), +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), +d2: S.Cpu, +w2: Mm.Buffers, +gs: N.Halfs(), +full: Gt.Full(vs), +t: W.Two.is(vs, two), +o: N.Rests(g, d2, w2),
  +q: S.Control.is(w, 0, 0), h: N.Within.go(j, a, la, l, g, vs, v, d, w, hs), +pl: W.May(Tw(g), d, w), f: More.some(l, two, d, w, d2, w2, gs)) -> N.Within.go(1n+j, a, False{}, l, g, vs, v, d2, w2, List.append(&2, N.Half, hs, gs)):
  match j h:
    case 0n Tuple{+e, Tuple{+e2, Tuple{+c, _}}}:
      %Equal.sym(N.Halfs(), hs, Nil{}, e) : N.Within.go(1n, a, False{}, l, g, vs, v, d2, w2, List.append(&2, N.Half, _, gs))
      %e2 : N.Within.go(1n, a, False{}, l, g, vs, _, d2, w2, gs)
      more.last(a, l, g, vs, w, (q, W.may(Tw(g), vs, d, w, c, pl)), d2, w2, gs, o, f(vs)(full)(c)(t))
    case 1n+(+k) Inl{Tuple{+ws, Tuple{+u, Tuple{+ps, Tuple{Tuple{Tuple{y, +r}, i}, Tuple{+e, rest}}}}}}:
      Inl{(ws, (u, (List.append(&2, N.Half, ps, gs), (((y, r), i), ((%Equal.sym(N.Halfs(), hs, List.append(&2, N.Half, N.Turn.half(ws, u), ps), e) : {List.append(&2, N.Half, _, gs) == List.append(&2, N.Half, N.Turn.half(ws, u), List.append(&2, N.Half, ps, gs)) : N.Halfs()}; W.app.app(N.Turn.half(ws, u), ps, gs)),
        more.within(k, False{}, la, l, g, two, ws, u, d, w, ps, d2, w2, gs, Gt.turn.full(vs, v, ws, u, full, r), W.two.turn(vs, v, ws, u, two, t, r), o, q, rest, pl, f))))))}
    case 1n+(+k) Inr{Inl{Tuple{+ws, Tuple{+u, Tuple{Tuple{+b, +sy}, rest}}}}}:
      +fw = W.full.bulk(Tw(g), vs, v, ws, u, full, b)
      Inr{Inl{(ws, (u, ((b, sy), more.within(k, False{}, la, l, g, two, ws, u, d, w, hs, d2, w2, gs, fw, W.two.marked(Tw(g), vs, v, ws, u, two, t, fw, b), o, q, rest, pl, f))))}}
    case 1n+(+k) Inr{Inr{Tuple{+u, Tuple{+a2, Tuple{b, rest}}}}}:
      Inr{Inr{(u, (a2, (b, more.within(k, a2, la, l, g, two, vs, u, d, w, hs, d2, w2, gs, full, t, o, q, rest, pl, f))))}}

def more(j: Nat, +a: Bool, +la: Bool, +l: Nat, +g: N.Prog, +two: U32, +vs: W.Vars(), +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), +d2: S.Cpu, +w2: Mm.Buffers, +gs: N.Halfs(), +full: Gt.Full(vs), +t: W.Two.is(vs, two), +o: N.Rests(g, d2, w2),
  +q: S.Control.is(w, 0, 0), h: N.Within.go(j, a, la, l, g, vs, v, d, w, hs), +pl: W.Plain(d, w), f: More.some(l, two, d, w, d2, w2, gs)) -> N.Within.go(1n+j, a, False{}, l, g, vs, v, d2, w2, List.append(&2, N.Half, hs, gs)):
  more.within(j, a, la, l, g, two, vs, v, d, w, hs, d2, w2, gs, full, t, o, q, h, Inl{pl}, f)
