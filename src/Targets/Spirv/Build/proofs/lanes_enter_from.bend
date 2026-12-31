# From the boards to Enter, for a lane that decides
# =================================================
#
# The first part of Work.start, on the variables that Group.decide leaves for it (Met of ./lanes_decide_enter.bend): the lane comes to Enter with the record of the offer in T (First), and knows what it knew.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/assign.bend as A
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/takes_text.bend as X
import ../../Machine/proofs/takes_run.bend as Tr
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/decides_text.bend as Y
import ./lanes_decide_enter.bend as De

def Xs() -> Data:
  List<&2, U32>

# what Group.decide sets before the work
def Sets(+en: U32, +f: U32, +rd: U32, +low: U32) -> L.Sets():
  [L.Known{G.Lo(), low}, L.Known{G.Ready(), rd}, L.Known{G.Aged(), en}, L.Known{G.Allowed(), f}, L.Known{G.Stage(), 0}]

def Names() -> Xs():
  [G.Lo(), G.Ready(), G.Aged(), G.Allowed(), G.Stage()]

def met(+vs: Xs(), +en: U32, +f: U32, +rd: U32, +p: U32, +me: U32, +pc: U32) -> {De.Met(vs, en, f, rd, p, me, pc) == L.Puts(Sets(en, f, rd, Y.Low(p, me, pc)), vs) : Xs()}:
  {==}

# LEMMA: what was known and is no such name is known after it
def stays(+kn: L.Sets(), +vs: Xs(), +en: U32, +f: U32, +rd: U32, +p: U32, +me: U32, +pc: U32, +r: L.Room(vs), +h: L.Has.all(kn, vs), n: L.Sets.not(kn, Names())) -> L.Has.all(kn, De.Met(vs, en, f, rd, p, me, pc)):
  L.keep(kn, Sets(en, f, rd, Y.Low(p, me, pc)), Names(), vs, r, {==}, {==}, h, n)

def room(+vs: Xs(), +en: U32, +f: U32, +rd: U32, +p: U32, +me: U32, +pc: U32, +r: L.Room(vs)) -> L.Room(De.Met(vs, en, f, rd, p, me, pc)):
  L.room.puts(Sets(en, f, rd, Y.Low(p, me, pc)), vs, r)

# What the lane knows
# -------------------

def Knows(+l: Nat, +two: Nat, +b: Bool) -> L.Sets():
  [L.Known{G.Me(), Gr.U(l)}, L.Known{G.Base(), Gr.U(Nat.mul(l, Sl.Slice.size(two)))}, L.Known{G.Rel(), Gr.U(Sl.Slice.links(two))}, L.Known{Ma.Two(), Gr.U(two)}, L.Known{G.Bank(), Me.Bit(b)}, L.Known{G.Aside(), 0}, L.Known{G.Fc(), 0}]

def Column(+k: Nat, +xs: Xs(), +lo: U32, +hi: U32) -> L.Sets():
  [L.Known{lo, U32{Bt.Column(32n, k, xs)}}, L.Known{hi, U32{Bt.Column(32n, k, Bt.After(32n, xs))}}]

def there(+vs: Xs(), r: L.Room(vs)) -> A.Yes(Bt.Vars.there(U32.to_nat(G.Vars()), 0, vs)):
  r

def knows(+l: Nat, +two: Nat, +b: Bool, +e: U32, +ws: Xs(), +bs: Mm.Buffers, +r: L.Room(ws), +sl: Bt.Slot.is(bs, two, l, 47n, e), h: L.Has.all(Knows(l, two, b), ws)) -> Bt.Knows(ws, bs, two, l, b, e):
  (h1, (h2, (h3, (h4, (h5, _))))) = h
  (there(ws, r), (h1, (h2, (h3, (h4, (h5, sl))))))

def Board(+xs: Xs()) -> L.Sets():
  Con{L.Known{G.J(), Gr.U(List.length(&2, U32, xs))}, L.And.more(Column(0n, xs, G.FL(), G.FH()), L.And.more(Column(2n, xs, G.OL(), G.OH()), L.And.more(Column(3n, xs, G.PL(), G.PH()), Column(4n, xs, G.QL(), G.QH()))))}

def board.in(+vs: Xs(), +xs: Xs(), h: Bt.Board.read(vs, xs)) -> L.Has.all(Board(xs), vs):
  (a, ((b1, b2), ((c1, c2), ((d1, d2), (e1, e2))))) = h
  (a, (b1, (b2, (c1, (c2, (d1, (d2, (e1, (e2, Unit{})))))))))

def board.out(+vs: Xs(), +xs: Xs(), h: L.Has.all(Board(xs), vs)) -> Bt.Board.read(vs, xs):
  (a, (b1, (b2, (c1, (c2, (d1, (d2, (e1, (e2, _))))))))) = h
  (a, ((b1, b2), ((c1, c2), ((d1, d2), (e1, e2)))))

# The offer
# ---------

# the lane takes the offer k of the lane j, whose record is the word a
def Comes(+l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +vs: Xs(), +bs: Mm.Buffers) -> Type:
  X.Enters(vs, bs, two, l, b, xs)

def open.none(+l: Nat, +xs: Xs(), +f: {A.Free(Gr.Nth(l, xs)) == True{} : Bool}, h: {A.Free(Gr.Nth(l, xs)) && Bool.not(Nat.is_eq(A.Open(Gr.Nth(l, xs)), 0n)) == False{} : Bool}) -> {A.Gives(xs, l) == 0n : Nat}:
  %Equal.sym(Nat, A.Open(Gr.Nth(l, xs)), 0n, Tr.free.none(Gr.Nth(l, xs), h, f)) : {Nat.min(_, Nat.sub(A.Frees(xs), A.Opens(A.First(l, xs)))) == 0n : Nat}
  {==}

def outcome(q: Bool, +l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +vs: Xs(), +bs: Mm.Buffers, g: {q == True{} : Bool}, h: X.Outcome(q, vs, bs, bs, two, l, b, 0n, xs)) -> Comes(l, two, b, xs, vs, bs):
  match q:
    case True{}:
      h
    case False{}:
      K.ff(Comes(l, two, b, xs, vs, bs), g)

def aside(+l: Nat, +two: Nat, +b: Bool, +ws: Xs(), h: L.Has.all(Knows(l, two, b), ws)) -> Bt.Vars.has(ws, G.Aside(), 0):
  (_, (_, (_, (_, (_, (a, _)))))) = h
  a

def fc(+l: Nat, +two: Nat, +b: Bool, +ws: Xs(), h: L.Has.all(Knows(l, two, b), ws)) -> Bt.Vars.has(ws, G.Fc(), Gr.U(0n)):
  (_, (_, (_, (_, (_, (_, (a, _))))))) = h
  a

# LEMMA. w: the word that the lane shows itself. A free lane has no offer
def from(+l: Nat, +two: Nat, +b: Bool, +e: U32, +xs: Xs(), +vs: Xs(), +bs: Mm.Buffers, +en: U32, +f: U32, +rd: U32, +p: U32, +me: U32, +pc: U32, +w: U32, +r: L.Room(vs), +len: A.Yes(Nat.is_le(List.length(&2, U32, xs), 64n)), +l64: A.Yes(Nat.is_lt(l, 64n)), +o4: A.Yes(Nat.is_le(A.Open(Gr.Nth(l, xs)), 4n)),
    +no: {A.Free(Gr.Nth(l, xs)) && Bool.not(Nat.is_eq(A.Open(Gr.Nth(l, xs)), 0n)) == False{} : Bool}, +kn: L.Has.all(Knows(l, two, b), vs), +bo: Bt.Board.read(vs, xs), +sl: Bt.Slot.is(bs, two, l, 47n, e), +sh: Bt.Shown(xs, 0n, bs, two, b, e), +sw: Bt.Slot.is(bs, two, l, Bt.Place(b, 0n), w),
    +g: {X.Goes(xs, l, 0) == True{} : Bool}) -> Comes(l, two, b, xs, De.Met(vs, en, f, rd, p, me, pc), bs):
  +ws = De.Met(vs, en, f, rd, p, me, pc)
  +rw = room(vs, en, f, rd, p, me, pc, r)
  +k2 = stays(Knows(l, two, b), vs, en, f, rd, p, me, pc, r, kn, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))
  +b2 = board.out(ws, xs, stays(Board(xs), vs, en, f, rd, p, me, pc, r, board.in(vs, xs, bo), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))
  +lt = Nat.is_lt(A.Frees(A.First(l, xs)), A.Opens(xs))
  +fr = K.and.l(A.Free(Gr.Nth(l, xs)), lt, K.and.r(U32.is_ne(U32.or(Gr.U(l), 0), 0), A.Free(Gr.Nth(l, xs)) && lt, g))
  +mk = {(%Equal.sym(Nat, A.Gives(xs, l), 0n, open.none(l, xs, fr, no)) : {Bt.Marked(_, 0n, bs, two, l) == Some{bs} : Maybe<&2, Mm.Buffers>}; {==}) : {Bt.Marked(A.Gives(xs, l), 0n, bs, two, l) == Some{bs} : Maybe<&2, Mm.Buffers>}}
  outcome(X.Goes(xs, l, 0), l, two, b, xs, ws, bs, g, Tr.works()(ws, bs, bs, two, l, b, e, xs, 0n, 0, w, len, l64, o4, no, knows(l, two, b, e, ws, bs, rw, sl, k2), b2, fc(l, two, b, ws, k2), aside(l, two, b, ws, k2), sh, sw, mk))
