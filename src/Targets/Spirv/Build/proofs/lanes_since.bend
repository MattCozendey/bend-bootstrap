# The turns since a call, one turn longer
# =======================================
#
# Since of lanes_now.bend is a walk that stays in its call: once it has a fork, it comes to no function of the program. LEMMA walk: it is a walk. LEMMAS start, none, more: how it gets one turn longer.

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

# LEMMA
def walk(j: Nat, +a: Bool, +la: Bool, +l: Nat, +g: N.Prog, +vs: W.Vars(), +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), h: N.Since.go(j, a, la, l, g, vs, v, d, w, hs)) -> N.Walk.go(j, a, la, N.Prog.two(g), vs, v, d, w, hs):
  match j h:
    case 0n h0:
      h0
    case 1n+(+k) Inl{h1}:
      within(1n+k, a, la, l, g, vs, v, d, w, hs, h1)
    case 1n+(+k) Inr{Inl{Tuple{+ws, Tuple{+u, Tuple{Tuple{r, Tuple{+e, _}}, rest}}}}}:
      Inl{(ws, (u, (hs, (r, ((%Equal.sym(N.Halfs(), N.Turn.half(ws, u), Nil{}, e) : {hs == List.append(&2, N.Half, _, hs) : N.Halfs()}; {==}), walk(k, False{}, la, l, g, ws, u, d, w, hs, rest))))))}
    case 1n+(+k) Inr{Inr{Inl{Tuple{+ws, Tuple{+u, Tuple{Tuple{b, _}, rest}}}}}}:
      Inr{Inl{(ws, (u, (b, walk(k, False{}, la, l, g, ws, u, d, w, hs, rest))))}}
    case 1n+(+k) Inr{Inr{Inr{Tuple{+u, Tuple{+a2, Tuple{Tuple{b, Tuple{e, _}}, rest}}}}}}:
      Inr{Inr{(u, (a2, ((b, e), walk(k, a2, la, l, g, vs, u, d, w, hs, rest))))}}

# One turn longer
# ---------------

def Is.nil(xs: N.Halfs()) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

# no turn yet
def start(+l: Nat, +g: N.Prog, +c: S.Cpu, +v: Mm.Buffers, h: S.Vars.cpu(S.Cpu.vars(c, Gr.U(N.Prog.two(g))), c)) -> N.Since(0n, l, g, c, v, c, v, False{}, Nil{}):
  ({==}, ({==}, (h, {==})))

def of.nil(+gs: N.Halfs(), +hs: N.Halfs(), +e: {gs == Nil{} : N.Halfs()}) -> {hs == List.append(&2, N.Half, gs, hs) : N.Halfs()}:
  %Equal.sym(N.Halfs(), gs, Nil{}, e) : {hs == List.append(&2, N.Half, _, hs) : N.Halfs()}
  {==}

def nil.l(a: N.Halfs(), +b: N.Halfs(), +e: {Nil{} == List.append(&2, N.Half, a, b) : N.Halfs()}) -> {a == Nil{} : N.Halfs()}:
  match a e:
    case Nil{} _:
      {==}
    case Con{+x, +r} e:
      K.ft({Con{x, r} == Nil{} : N.Halfs()}, Equal.cong(N.Halfs(), Bool, l => Is.nil(l), Nil{}, Con{x, List.append(&2, N.Half, r, b)}, e))

def nil.r(+a: N.Halfs(), +b: N.Halfs(), +e: {Nil{} == List.append(&2, N.Half, a, b) : N.Halfs()}) -> {Nil{} == b : N.Halfs()}:
  Equal.trans(N.Halfs(), Nil{}, List.append(&2, N.Half, a, b), b, e, Equal.sym(N.Halfs(), b, List.append(&2, N.Half, a, b), of.nil(a, b, nil.l(a, b, e))))

def of.within(j: Nat, +a: Bool, +la: Bool, +l: Nat, +g: N.Prog, +vs: W.Vars(), +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), h: N.Within.go(j, a, la, l, g, vs, v, d, w, hs)) -> N.Since.go(j, a, la, l, g, vs, v, d, w, hs):
  match j h:
    case 0n h0:
      h0
    case 1n+_ h1:
      Inl{h1}

def Tw(+g: N.Prog) -> Nat:
  N.Prog.two(g)

# a turn without a fork: it comes to no function of the program, or it is not sure to come to the next call, and goes back from no collection
def Free(+l: Nat, +g: N.Prog, +ws: W.Vars(), +u: Mm.Buffers) -> Data:
  Gc.Alt(N.Inside(l, g, ws, u), N.Passes(l, ws, u))

# as More of lanes_walk_more.bend, for a turn without a fork
def More.none(+l: Nat, +g: N.Prog, +two: U32, +d: S.Cpu, +w: Mm.Buffers, +d2: S.Cpu, +w2: Mm.Buffers) -> Type:
  @+us: W.Vars() -> @+fu: Gt.Full(us) -> @b: S.Vars.cpu(us, d) -> @+tu: W.Two.is(us, two) -> Hp.Ex(W.Vars(), ws => Gc.And(W.Turns.to(us, w, ws, w2), Gc.And(S.Vars.cpu(ws, d2), Gc.And({N.Turn.half(ws, w2) == Nil{} : N.Halfs()}, Free(l, g, ws, w2)))))

def none.last(+a: Bool, +l: Nat, +g: N.Prog, +vs: W.Vars(), +v: Mm.Buffers, q: Gc.And(S.Control.is(v, 0, 0), N.Turn.may(Tw(g), vs, v)), +d2: S.Cpu, +w2: Mm.Buffers, h: Hp.Ex(W.Vars(), ws => Gc.And(W.Turns.to(vs, v, ws, w2), Gc.And(S.Vars.cpu(ws, d2), Gc.And({N.Turn.half(ws, w2) == Nil{} : N.Halfs()}, Free(l, g, ws, w2)))))) -> N.Since.go(1n, a, False{}, l, g, vs, v, d2, w2, Nil{}):
  (+ws, h1) = h
  (r, h2) = h1
  (c, e) = h2
  Inr{Inl{(ws, (w2, (((q, r), e), ({==}, ({==}, (c, {==}))))))}}

# LEMMA. There was no fork yet, and the turn has none: it may come to any function
def none.may(j: Nat, +a: Bool, +la: Bool, +l: Nat, +g: N.Prog, +two: U32, +vs: W.Vars(), +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, +d2: S.Cpu, +w2: Mm.Buffers, +full: Gt.Full(vs), +t: W.Two.is(vs, two), +q: S.Control.is(w, 0, 0), h: N.Since.go(j, a, la, l, g, vs, v, d, w, Nil{}), +pl: W.May(Tw(g), d, w), f: More.none(l, g, two, d, w, d2, w2)) ->
  N.Since.go(1n+j, a, False{}, l, g, vs, v, d2, w2, Nil{}):
  match j h:
    case 0n Tuple{_, Tuple{+e, Tuple{+c, _}}}:
      %e : N.Since.go(1n, a, False{}, l, g, vs, _, d2, w2, Nil{})
      none.last(a, l, g, vs, w, (q, W.may(Tw(g), vs, d, w, c, pl)), d2, w2, f(vs)(full)(c)(t))
    case 1n+(+k) Inl{Inl{Tuple{+ws, Tuple{+u, Tuple{+gs, Tuple{Tuple{Tuple{y, +r}, i}, Tuple{+e, rest}}}}}}}:
      Inr{Inl{(ws, (u, (((y, r), (nil.l(N.Turn.half(ws, u), gs, e), Inl{i})), none.may(k, False{}, la, l, g, two, ws, u, d, w, d2, w2, Gt.turn.full(vs, v, ws, u, full, r), W.two.turn(vs, v, ws, u, two, t, r), q,
        of.within(k, False{}, la, l, g, ws, u, d, w, Nil{}, (%Equal.sym(N.Halfs(), Nil{}, gs, nil.r(N.Turn.half(ws, u), gs, e)) : N.Within.go(k, False{}, la, l, g, ws, u, d, w, _); rest)), pl, f))))}}
    case 1n+(+k) Inl{Inr{Inl{Tuple{+ws, Tuple{+u, Tuple{Tuple{+b, +sy}, rest}}}}}}:
      +fw = W.full.bulk(Tw(g), vs, v, ws, u, full, b)
      Inr{Inr{Inl{(ws, (u, ((b, sy), none.may(k, False{}, la, l, g, two, ws, u, d, w, d2, w2, fw, W.two.marked(Tw(g), vs, v, ws, u, two, t, fw, b), q, of.within(k, False{}, la, l, g, ws, u, d, w, Nil{}, rest), pl, f))))}}}
    case 1n+(+k) Inl{Inr{Inr{Tuple{+u, Tuple{+a2, Tuple{b, rest}}}}}}:
      Inr{Inr{Inr{(u, (a2, (b, none.may(k, a2, la, l, g, two, vs, u, d, w, d2, w2, full, t, q, of.within(k, a2, la, l, g, vs, u, d, w, Nil{}, rest), pl, f))))}}}
    case 1n+(+k) Inr{Inl{Tuple{+ws, Tuple{+u, Tuple{Tuple{Tuple{y, +r}, e}, rest}}}}}:
      Inr{Inl{(ws, (u, (((y, r), e), none.may(k, False{}, la, l, g, two, ws, u, d, w, d2, w2, Gt.turn.full(vs, v, ws, u, full, r), W.two.turn(vs, v, ws, u, two, t, r), q, rest, pl, f))))}}
    case 1n+(+k) Inr{Inr{Inl{Tuple{+ws, Tuple{+u, Tuple{Tuple{+b, +sy}, rest}}}}}}:
      +fw = W.full.bulk(Tw(g), vs, v, ws, u, full, b)
      Inr{Inr{Inl{(ws, (u, ((b, sy), none.may(k, False{}, la, l, g, two, ws, u, d, w, d2, w2, fw, W.two.marked(Tw(g), vs, v, ws, u, two, t, fw, b), q, rest, pl, f))))}}}
    case 1n+(+k) Inr{Inr{Inr{Tuple{+u, Tuple{+a2, Tuple{b, rest}}}}}}:
      Inr{Inr{Inr{(u, (a2, (b, none.may(k, a2, la, l, g, two, vs, u, d, w, d2, w2, full, t, q, rest, pl, f))))}}}

def none(j: Nat, +a: Bool, +la: Bool, +l: Nat, +g: N.Prog, +two: U32, +vs: W.Vars(), +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, +d2: S.Cpu, +w2: Mm.Buffers, +full: Gt.Full(vs), +t: W.Two.is(vs, two), +q: S.Control.is(w, 0, 0), h: N.Since.go(j, a, la, l, g, vs, v, d, w, Nil{}), +pl: W.Plain(d, w), f: More.none(l, g, two, d, w, d2, w2)) ->
  N.Since.go(1n+j, a, False{}, l, g, vs, v, d2, w2, Nil{}):
  none.may(j, a, la, l, g, two, vs, v, d, w, d2, w2, full, t, q, h, Inl{pl}, f)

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

# LEMMA. The turn comes to no function of the program: it may have a fork, whatever there was before
def more.may(j: Nat, +a: Bool, +la: Bool, +l: Nat, +g: N.Prog, +two: U32, +vs: W.Vars(), +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), +d2: S.Cpu, +w2: Mm.Buffers, +gs: N.Halfs(), +full: Gt.Full(vs), +t: W.Two.is(vs, two), +o: N.Rests(g, d2, w2),
  +q: S.Control.is(w, 0, 0), h: N.Since.go(j, a, la, l, g, vs, v, d, w, hs), +pl: W.May(Tw(g), d, w), f: More.some(l, two, d, w, d2, w2, gs)) -> N.Since.go(1n+j, a, False{}, l, g, vs, v, d2, w2, List.append(&2, N.Half, hs, gs)):
  match j h:
    case 0n h0:
      Inl{more.within(0n, a, la, l, g, two, vs, v, d, w, hs, d2, w2, gs, full, t, o, q, h0, pl, f)}
    case 1n+(+k) Inl{h1}:
      Inl{more.within(1n+k, a, la, l, g, two, vs, v, d, w, hs, d2, w2, gs, full, t, o, q, h1, pl, f)}
    case 1n+(+k) Inr{Inl{Tuple{+ws, Tuple{+u, Tuple{Tuple{Tuple{y, +r}, e}, rest}}}}}:
      Inr{Inl{(ws, (u, (((y, r), e), more.may(k, False{}, la, l, g, two, ws, u, d, w, hs, d2, w2, gs, Gt.turn.full(vs, v, ws, u, full, r), W.two.turn(vs, v, ws, u, two, t, r), o, q, rest, pl, f))))}}
    case 1n+(+k) Inr{Inr{Inl{Tuple{+ws, Tuple{+u, Tuple{Tuple{+b, +sy}, rest}}}}}}:
      +fw = W.full.bulk(Tw(g), vs, v, ws, u, full, b)
      Inr{Inr{Inl{(ws, (u, ((b, sy), more.may(k, False{}, la, l, g, two, ws, u, d, w, hs, d2, w2, gs, fw, W.two.marked(Tw(g), vs, v, ws, u, two, t, fw, b), o, q, rest, pl, f))))}}}
    case 1n+(+k) Inr{Inr{Inr{Tuple{+u, Tuple{+a2, Tuple{b, rest}}}}}}:
      Inr{Inr{Inr{(u, (a2, (b, more.may(k, a2, la, l, g, two, vs, u, d, w, hs, d2, w2, gs, full, t, o, q, rest, pl, f))))}}}

def more(j: Nat, +a: Bool, +la: Bool, +l: Nat, +g: N.Prog, +two: U32, +vs: W.Vars(), +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), +d2: S.Cpu, +w2: Mm.Buffers, +gs: N.Halfs(), +full: Gt.Full(vs), +t: W.Two.is(vs, two), +o: N.Rests(g, d2, w2),
  +q: S.Control.is(w, 0, 0), h: N.Since.go(j, a, la, l, g, vs, v, d, w, hs), +pl: W.Plain(d, w), f: More.some(l, two, d, w, d2, w2, gs)) -> N.Since.go(1n+j, a, False{}, l, g, vs, v, d2, w2, List.append(&2, N.Half, hs, gs)):
  more.may(j, a, la, l, g, two, vs, v, d, w, hs, d2, w2, gs, full, t, o, q, h, Inl{pl}, f)
