# The slice of a lane that writes full or short
# =============================================
#
# As ./lanes_inside_slice.bend, and the lane wrote one link more: At.full or At.short of ../../Machine/group.bend, which is 1 now. So a lane does that has no room for the cells that it is to show.
#
#   Li          the link
#   Free        the link i is another one, and in no zone
#   low, link   LEMMAS: a word below 6, and a link that is free, stay

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Link/proofs/rel.bend as Lr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/turn_touches.bend as Tt
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_saved.bend as Sa
import ./lanes_saved_places.bend as Pl
import ./lanes_rest.bend as Re
import ./lanes_rest_view.bend as V
import ./lanes_rest_word.bend as Wo
import ./lanes_rest_slots.bend as Sx
import ./lanes_own_zones.bend as Oz
import ./lanes_known_on.bend as Ko
import ./lanes_clean_code.bend as Cc
import ./lanes_fresh_code.bend as Fc
import ./lanes_joins_slice.bend as Js

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

# the link that the lane writes: short, or full
def Li(b: Bool) -> U32:
  match b:
    case True{}:
      89
    case False{}:
      87

# the zones of the links with this one
def Rel(+li: Bool) -> Zo.Zones():
  Con{Sa.One.word(U32.to_nat(Li(li))), Wo.Rel()}

# the link i stays
def Free(+li: Bool, +i: U32) -> Data:
  No(Zo.Zones.have(Rel(li), Wo.At0(i)))

# this link is not full, or it is not the one
def free(li: Bool, +i: U32, a: Free(True{}, i), c: Free(False{}, i)) -> Free(li, i):
  match li:
    case True{}:
      a
    case False{}:
      c

# The words by name
# -----------------

# the words 30, 31, 44, 45: the registers for the arrays. 42: where the old space starts. The others: high halves
def Named() -> List<&2, Nat>:
  [17n, 19n, 21n, 23n, 25n, 27n, 29n, 30n, 31n, 41n, 42n, 43n, 44n, 45n, 51n, 55n, 57n, 64n, 65n, 32n, 33n, 34n, 35n, 36n, 37n, 38n, 39n]

def Sames(ps: List<&2, Nat>, +l: Nat, +two: Nat, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{+p, rest}:
      Gc.And({Me.Read(w, 0, U32.add(Ko.Start(l, two), Gr.U(p))) == Me.Read(u, 0, U32.add(Ko.Start(l, two), Gr.U(p))) : Mu()}, Sames(rest, l, two, u, w))

def Link.same(+two: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +i: U32) -> Data:
  {S.Link(w, two, i) == S.Link(u, two, i) : Mu()}

def Steady(l: Nat, +two: Nat, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  match l:
    case 0n:
      Gc.Alt(Hp.Ex(U32, m => Gc.And(S.Link.is(u, two, G.At.mode(), m), No(U32.is_eq(m, G.Mode.new())))), Gc.And(Gc.And(Link.same(two, u, w, 20), Link.same(two, u, w, 21)), Gc.And(Link.same(two, u, w, 44), Link.same(two, u, w, 45))))
    case 1n++i:
      Sames(Named(), 1n+i, two, u, w)

# Where a word is
# ---------------

def Zones(+g: N.Prog, +l: Nat, +cs: S.Cells, +li: Bool) -> Zo.Zones():
  Re.Zones(g, l, cs, Nil{}, [Li(li)], Nil{})

def Start(+l: Nat, +two: Nat) -> Nat:
  Nat.mul(l, Sl.Slice.size(two))

# the zone of the link
def One(+a: Nat, +two: Nat, +li: Bool) -> Zo.Zones():
  Re.Link.zones([Li(li)], a, two)

def Mine(+a: Nat, +two: Nat, +li: Bool) -> Zo.Zones():
  List.append(&2, Zo.Zone, Sa.Control(a, two), One(a, two, li))

# only the zones of control, and that of the link, have words of control
def rest.no(+g: N.Prog, +l: Nat, +cs: S.Cells, +li: Bool, +j: U32, +h: No(Zo.Zones.have(Sa.Control(Start(l, N.Prog.two(g)), N.Prog.two(g)), Wo.At0(j))), +h2: No(Zo.Zones.have(One(Start(l, N.Prog.two(g)), N.Prog.two(g), li), Wo.At0(j)))) -> No(Zo.Zones.have(Zones(g, l, cs, li), Wo.At0(j))):
  +two = N.Prog.two(g)
  +last = {Sa.Spots(Re.Own.all(N.Cells.lanes(cs), l, N.Prog.layout(g))) : Zo.Zones()}
  Wo.app(Sa.Control(Start(l, two), two), List.append(&2, Zo.Zone, One(Start(l, two), two, li), List.append(&2, Zo.Zone, Sa.Arrays(l), last)), Wo.At0(j), h, Wo.app(One(Start(l, two), two, li), List.append(&2, Zo.Zone, Sa.Arrays(l), last), Wo.At0(j), h2,
    Wo.app(Sa.Arrays(l), last, Wo.At0(j), Wo.arrays.no(l, j), Wo.spots.no(Re.Own.all(N.Cells.lanes(cs), l, N.Prog.layout(g)), j))))

def Top(+a: Nat, +two: Nat) -> Nat:
  Nat.add(Nat.add(a, Sl.Slice.links(two)), 104n)

def past(+a: Nat, +two: Nat, +n: Nat) -> Gc.Le(Nat.add(a, 6n), Nat.add(Nat.add(a, Sl.Slice.links(two)), n)):
  K.le.trans(Nat.add(a, 6n), Nat.add(a, 66n), Nat.add(Nat.add(a, Sl.Slice.links(two)), n), K.le.mono(a, 6n, 66n, {==}), Js.past(a, two, n))

def control.low(+a: Nat, +two: Nat) -> V.Low(Sa.Control(a, two), Nat.add(a, 6n), Top(a, two)):
  +c = Nat.add(a, Sl.Slice.links(two))
  (Inr{(K.le.refl(Nat.add(a, 6n)), K.le.trans(Nat.add(Nat.add(a, 6n), Nat.sub(Sl.Slice.links(two), 6n)), c, Top(a, two), Wo.low.end(a, two), K.le.add(c, 104n)))},
    (Inr{(past(a, two, 20n), Js.in.top(a, two, 20n, 1n, {==}))}, (Inr{(past(a, two, 21n), Js.in.top(a, two, 21n, 1n, {==}))}, (Inr{(past(a, two, 22n), Js.in.top(a, two, 22n, 1n, {==}))}, (Inr{(past(a, two, 44n), Js.in.top(a, two, 44n, 1n, {==}))}, (Inr{(past(a, two, 45n), Js.in.top(a, two, 45n, 1n, {==}))}, (Inr{(past(a, two, 103n), Js.in.top(a, two, 103n, 1n, {==}))},
      (Inr{(past(a, two, 96n), Js.in.top(a, two, 96n, 4n, {==}))}, Unit{}))))))))

def low.no(+a: Nat, +two: Nat, +p: Nat, +j: U32, +e: {U32.to_nat(j) == Nat.add(a, p) : Nat}, +h: Gc.Le(1n+p, 6n)) -> No(Zo.Zones.have(Sa.Control(a, two), Wo.At0(j))):
  V.out(Sa.Control(a, two), j, Nat.add(a, 6n), Top(a, two), control.low(a, two), Inl{(%Equal.sym(Nat, U32.to_nat(j), Nat.add(a, p), e) : Gc.Le(1n+_, Nat.add(a, 6n)); (%K.add.succ(a, p) : Gc.Le(_, Nat.add(a, 6n)); K.le.mono(a, 1n+p, 6n, h)))})

def one.low(+a: Nat, +two: Nat, +li: Bool, +p: Nat, +j: U32, +e: {U32.to_nat(j) == Nat.add(a, p) : Nat}, +h: Gc.Le(1n+p, 6n)) -> No(Zo.Zones.have(One(a, two, li), Wo.At0(j))):
  +c = Nat.add(a, Sl.Slice.links(two))
  +i = U32.to_nat(Li(li))
  V.out(One(a, two, li), j, Nat.add(a, 6n), Nat.add(Nat.add(c, i), 1n), (Inr{(past(a, two, i), K.le.refl(Nat.add(Nat.add(c, i), 1n)))}, Unit{}), Inl{(%Equal.sym(Nat, U32.to_nat(j), Nat.add(a, p), e) : Gc.Le(1n+_, Nat.add(a, 6n)); (%K.add.succ(a, p) : Gc.Le(_, Nat.add(a, 6n)); K.le.mono(a, 1n+p, 6n, h)))})

def or.left(a: Bool, +c: Bool, h: No(Bool.or(a, c))) -> No(a):
  match a:
    case True{}:
      h
    case False{}:
      {==}

def or.right(a: Bool, +c: Bool, h: No(Bool.or(a, c))) -> No(c):
  match a:
    case True{}:
      K.ft(No(c), h)
    case False{}:
      h

def free.rel(+li: Bool, +i: U32, +h: Free(li, i)) -> No(Zo.Zones.have(Wo.Rel(), Wo.At0(i))):
  or.right(Zo.Zone.has(Sa.One.word(U32.to_nat(Li(li))), Wo.At0(i)), Zo.Zones.have(Wo.Rel(), Wo.At0(i)), h)

def free.one(+li: Bool, +i: U32, +h: Free(li, i)) -> No(Zo.Zones.have([Sa.One.word(U32.to_nat(Li(li)))], Wo.At0(i))):
  %Equal.sym(Bool, Zo.Zone.has(Sa.One.word(U32.to_nat(Li(li))), Wo.At0(i)), False{}, or.left(Zo.Zone.has(Sa.One.word(U32.to_nat(Li(li))), Wo.At0(i)), Zo.Zones.have(Wo.Rel(), Wo.At0(i)), h)) : No(Bool.or(_, False{}))
  {==}

def one.high(+a: Nat, +two: Nat, +li: Bool, +i: U32, +j: U32, +e: {U32.to_nat(j) == Nat.add(Nat.add(a, Sl.Slice.links(two)), U32.to_nat(i)) : Nat}, +h: Free(li, i)) -> No(Zo.Zones.have(One(a, two, li), Wo.At0(j))):
  Wo.moved([Sa.One.word(U32.to_nat(Li(li)))], Nat.add(a, Sl.Slice.links(two)), i, j, e, free.one(li, i, h))

# as control.same of ./lanes_rest_word.bend, for each link that is not in the zones
def high.no(+a: Nat, +two: Nat, +i: U32, +j: U32, +e: {U32.to_nat(j) == Nat.add(Nat.add(a, Sl.Slice.links(two)), U32.to_nat(i)) : Nat}, +h: No(Zo.Zones.have(Wo.Rel(), Wo.At0(i)))) -> No(Zo.Zones.have(Sa.Control(a, two), Wo.At0(j))):
  +c = Nat.add(a, Sl.Slice.links(two))
  +z = {[Zo.Zone{True{}, 0, Nat.add(a, 6n), Nat.sub(Sl.Slice.links(two), 6n)}] : Zo.Zones()}
  Wo.app(z, Wo.Moved(Wo.Rel(), c), Wo.At0(j), V.out(z, j, 0n, c, (Inr{(K.le.of_zero(Nat.add(a, 6n)), Wo.low.end(a, two))}, Unit{}), Inr{(%Equal.sym(Nat, U32.to_nat(j), Nat.add(c, U32.to_nat(i)), e) : Gc.Le(c, _); K.le.add(c, U32.to_nat(i)))}), Wo.moved(Wo.Rel(), c, i, j, e, h))

# The words that stay
# -------------------

# v, x: what the lane l sees in u and in w
def Views(+g: N.Prog, +l: Nat, +cs: S.Cells, +li: Bool, +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Gc.Le(1n+l, 64n), Re.Room(N.Prog.two(g))), Gc.And(Sa.Keeps(Zones(g, l, cs, li), u, w), Gc.And(S.View.of(u, l, N.Prog.two(g), v), S.View.of(w, l, N.Prog.two(g), x))))

def view.same(+g: N.Prog, +l: Nat, +cs: S.Cells, +li: Bool, +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +p: Nat, +hp: Gc.Le(1n+p, Sl.Slice.size(N.Prog.two(g))), e: {Me.Read(w, 0, U32.add(Ko.Start(l, N.Prog.two(g)), Gr.U(p))) == Me.Read(u, 0, U32.add(Ko.Start(l, N.Prog.two(g)), Gr.U(p))) : Mu()}, h: Views(g, l, cs, li, u, w, v, x)) -> {Me.Read(x, 0, Gr.U(p)) == Me.Read(v, 0, Gr.U(p)) : Mu()}:
  (_, (_, (a, b))) = h
  +two = N.Prog.two(g)
  +j = {U32.add(Ko.Start(l, two), Gr.U(p)) : U32}
  K.trans3(Mu(), Me.Read(x, 0, Gr.U(p)), Me.Read(w, 0, j), Me.Read(u, 0, j), Me.Read(v, 0, Gr.U(p)), Js.view.at(l, two, w, x, p, hp, b), e, Equal.sym(Mu(), Me.Read(v, 0, Gr.U(p)), Me.Read(u, 0, j), Js.view.at(l, two, u, v, p, hp, a)))

def place(+g: N.Prog, +l: Nat, +cs: S.Cells, +li: Bool, +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +p: Nat, +hp: Gc.Le(1n+p, Sl.Slice.size(N.Prog.two(g))), h: Views(g, l, cs, li, u, w, v, x)) -> {U32.to_nat(U32.add(Ko.Start(l, N.Prog.two(g)), Gr.U(p))) == Nat.add(Start(l, N.Prog.two(g)), p) : Nat}:
  ((hl, ro), _) = h
  Oz.place(l, N.Prog.two(g), p, hl, hp, ro)

def kept(+g: N.Prog, +l: Nat, +cs: S.Cells, +li: Bool, +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +j: U32, +n: No(Zo.Zones.have(Sa.Control(Start(l, N.Prog.two(g)), N.Prog.two(g)), Wo.At0(j))), +n2: No(Zo.Zones.have(One(Start(l, N.Prog.two(g)), N.Prog.two(g), li), Wo.At0(j))), h: Views(g, l, cs, li, u, w, v, x)) -> {Me.Read(w, 0, j) == Me.Read(u, 0, j) : Mu()}:
  (_, (k, _)) = h
  V.same.read(u, w, 0, j, Pl.keeps(Zones(g, l, cs, li), u, w, 0, j, rest.no(g, l, cs, li, j, n, n2), k, {==}))

def small(+two: Nat, +p: Nat, +h: Gc.Le(1n+p, 66n)) -> Gc.Le(1n+p, Sl.Slice.size(two)):
  K.le.trans(1n+p, 128n, Sl.Slice.size(two), K.le.trans(1n+p, 66n, 128n, h, {==}), K.le.trans(128n, Sl.Slice.links(two), Sl.Slice.size(two), K.le.add(128n, Nat.mul(32n, two)), K.le.right(128n, Sl.Slice.links(two))))

# LEMMA: a word of the host
def low(+g: N.Prog, +l: Nat, +cs: S.Cells, +li: Bool, +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +p: Nat, +hp: Gc.Le(1n+p, 6n), +h: Views(g, l, cs, li, u, w, v, x)) -> {Me.Read(x, 0, Gr.U(p)) == Me.Read(v, 0, Gr.U(p)) : Mu()}:
  +two = N.Prog.two(g)
  +hs = {small(two, p, K.le.trans(1n+p, 6n, 66n, hp, {==})) : Gc.Le(1n+p, Sl.Slice.size(two))}
  +j = {U32.add(Ko.Start(l, two), Gr.U(p)) : U32}
  view.same(g, l, cs, li, u, w, v, x, p, hs, kept(g, l, cs, li, u, w, v, x, j, low.no(Start(l, two), two, p, j, place(g, l, cs, li, u, w, v, x, p, hs, h), hp), one.low(Start(l, two), two, li, p, j, place(g, l, cs, li, u, w, v, x, p, hs, h), hp), h), h)

def link(+g: N.Prog, +l: Nat, +cs: S.Cells, +li: Bool, +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +i: U32, +hi: Gc.Le(1n+U32.to_nat(i), 128n), +n: Free(li, i), +h: Views(g, l, cs, li, u, w, v, x)) -> Link.same(N.Prog.two(g), v, x, i):
  +two = N.Prog.two(g)
  +p = {Nat.add(Sl.Slice.links(two), U32.to_nat(i)) : Nat}
  +hp = {Sx.in.slice(two, U32.to_nat(i), hi) : Gc.Le(1n+p, Sl.Slice.size(two))}
  +a = {Start(l, two) : Nat}
  +j = {U32.add(Ko.Start(l, two), Gr.U(p)) : U32}
  +ej = {Equal.trans(Nat, U32.to_nat(j), Nat.add(a, p), Nat.add(Nat.add(a, Sl.Slice.links(two)), U32.to_nat(i)), place(g, l, cs, li, u, w, v, x, p, hp, h), Equal.sym(Nat, Nat.add(Nat.add(a, Sl.Slice.links(two)), U32.to_nat(i)), Nat.add(a, p), K.add.assoc(a, Sl.Slice.links(two), U32.to_nat(i)))) : {U32.to_nat(j) == Nat.add(Nat.add(a, Sl.Slice.links(two)), U32.to_nat(i)) : Nat}}
  %Equal.sym(U32, U32.add(Gr.U(Sl.Slice.links(two)), i), Gr.U(p), Wo.link.nat(two, i)) : {Me.Read(x, 0, _) == Me.Read(v, 0, _) : Mu()}
  view.same(g, l, cs, li, u, w, v, x, p, hp, kept(g, l, cs, li, u, w, v, x, j, high.no(a, two, i, j, ej, free.rel(li, i, n)), one.high(a, two, li, i, j, ej, n), h), h)

def links(+g: N.Prog, +l: Nat, +cs: S.Cells, +li: Bool, +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +i: U32, +y: U32, +hi: Gc.Le(1n+U32.to_nat(i), 128n), +n: Free(li, i), +h: Views(g, l, cs, li, u, w, v, x), +e: S.Link.is(v, N.Prog.two(g), i, y)) -> S.Link.is(x, N.Prog.two(g), i, y):
  Equal.trans(Mu(), S.Link(x, N.Prog.two(g), i), S.Link(v, N.Prog.two(g), i), Some{y}, link(g, l, cs, li, u, w, v, x, i, hi, n, h), e)

# What the state says of each lane
# --------------------------------

def status(+g: N.Prog, +l: Nat, +cs: S.Cells, +li: Bool, +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +h: Views(g, l, cs, li, u, w, v, x), s: N.Status.right(v)) -> N.Status.right(x):
  Equal.trans(Mu(), Me.Read(x, 0, Gr.U(0n)), Me.Read(v, 0, Gr.U(0n)), Some{0}, low(g, l, cs, li, u, w, v, x, 0n, {==}, h), s)

# the word full is 0 or 1 again: it is the link that is 1 now, or it stays
def Told(+li: Bool, +two: Nat, +x: Mm.Buffers) -> Data:
  S.Link.is(x, two, Li(li), 1)

def full(li: Bool, +g: N.Prog, +l: Nat, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +h: Views(g, l, cs, li, u, w, v, x), +t: Told(li, N.Prog.two(g), x), s: N.Full.right(N.Prog.two(g), v)) -> N.Full.right(N.Prog.two(g), x):
  match li h t s:
    case False{} _ t _:
      Inr{t}
    case True{} +h _ Inl{a}:
      Inl{links(g, l, cs, True{}, u, w, v, x, G.At.full(), 0, {==}, {==}, h, a)}
    case True{} +h _ Inr{a}:
      Inr{links(g, l, cs, True{}, u, w, v, x, G.At.full(), 1, {==}, {==}, h, a)}

# the registers, in the views
def Regs(ps: List<&2, Nat>, +v: Mm.Buffers, +x: Mm.Buffers) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{+p, rest}:
      Gc.And({Me.Read(x, 0, Gr.U(p)) == Me.Read(v, 0, Gr.U(p)) : Mu()}, Regs(rest, v, x))

def Lows(ps: List<&2, Nat>) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{+p, rest}:
      Gc.And(Gc.Le(1n+p, 66n), Lows(rest))

def regs.of(ps: List<&2, Nat>, +g: N.Prog, +l: Nat, +cs: S.Cells, +li: Bool, +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, q: Lows(ps), +h: Views(g, l, cs, li, u, w, v, x), s: Sames(ps, l, N.Prog.two(g), u, w)) -> Regs(ps, v, x):
  match ps q s:
    case Nil{} _ _:
      Unit{}
    case Con{+p, +rest} Tuple{a, q} Tuple{e, s}:
      (view.same(g, l, cs, li, u, w, v, x, p, small(N.Prog.two(g), p, a), e, h), regs.of(rest, g, l, cs, li, u, w, v, x, q, h, s))

def regs(+g: N.Prog, +i: Nat, +cs: S.Cells, +li: Bool, +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +h: Views(g, 1n+i, cs, li, u, w, v, x), s: Steady(1n+i, N.Prog.two(g), u, w)) -> Regs(Named(), v, x):
  regs.of(Named(), g, 1n+i, cs, li, u, w, v, x, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))), h, s)

def one(+v: Mm.Buffers, +x: Mm.Buffers, +p: U32, +y: U32, e: {Me.Read(x, 0, p) == Me.Read(v, 0, p) : Mu()}, h: Cc.Read(v, p, y)) -> Cc.Read(x, p, y):
  Equal.trans(Mu(), Me.Read(x, 0, p), Me.Read(v, 0, p), Some{y}, e, h)

# LEMMA
def blank(+n: Lr.Nums, +t: Nt.Wd, +v: Mm.Buffers, +x: Mm.Buffers, r: Regs(Named(), v, x), s: Fc.Blank(n, v, t)) -> Fc.Blank(n, x, t):
  (r17, (r19, (r21, (r23, (r25, (r27, (r29, (r30, (r31, (r41, (_, (r43, (r44, (r45, (r51, (r55, _)))))))))))))))) = r
  (a, (b, ((c1, (c2, (c3, (c4, (c5, c6))))), (d1, (d2, (d3, (d4, d5))))))) = s
  (Cc.has.kept(n, t, v, x, 15n, r30, r31, a), (Cc.has.kept(n, Nt.Wd.num{0n}, v, x, 22n, r44, r45, b), ((one(v, x, 17, 0, r17, c1), (one(v, x, 19, 0, r19, c2), (one(v, x, 21, 0, r21, c3), (one(v, x, 23, 0, r23, c4), (one(v, x, 25, 0, r25, c5), one(v, x, 27, 0, r27, c6)))))),
    (one(v, x, 29, 0, r29, d1), (one(v, x, 41, 0, r41, d2), (one(v, x, 43, 0, r43, d3), (one(v, x, 51, 0, r51, d4), one(v, x, 55, 0, r55, d5))))))))

def clear(+v: Mm.Buffers, +x: Mm.Buffers, r: Regs(Named(), v, x), s: Fc.Clear(v)) -> Fc.Clear(x):
  (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (r57, (r64, (r65, (r32, (r33, (r34, (r35, (r36, (r37, (r38, (r39, _))))))))))))))))))))))))))) = r
  (k0, (k1, (k2, (k3, (k4, (k5, (k6, (k7, (k8, (k9, k10)))))))))) = s
  (one(v, x, 57, 0, r57, k0), (one(v, x, 64, 0, r64, k1), (one(v, x, 65, 0, r65, k2), (one(v, x, 32, 0, r32, k3), (one(v, x, 33, 0, r33, k4), (one(v, x, 34, 0, r34, k5), (one(v, x, 35, 0, r35, k6), (one(v, x, 36, 0, r36, k7), (one(v, x, 37, 0, r37, k8), (one(v, x, 38, 0, r38, k9), one(v, x, 39, 0, r39, k10)))))))))))

def helper(+n: Lr.Nums, +v: Mm.Buffers, +x: Mm.Buffers, +r: Regs(Named(), v, x), s: Fc.Helper(n, v)) -> Fc.Helper(n, x):
  (b, (k0, (k1, (k2, (k3, (k4, (k5, (k6, (k7, (k8, (k9, k10))))))))))) = s
  (blank(n, Nt.Wd.raw{Nil{}}, v, x, r, b), clear(v, x, r, ((k0, (k1, (k2, (k3, (k4, (k5, (k6, (k7, (k8, (k9, k10)))))))))))))

def old(+v: Mm.Buffers, +x: Mm.Buffers, +y: U32, r: Regs(Named(), v, x), h: Cc.Read(v, 42, y)) -> Cc.Read(x, 42, y):
  (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (r42, _))))))))))) = r
  one(v, x, 42, y, r42, h)
