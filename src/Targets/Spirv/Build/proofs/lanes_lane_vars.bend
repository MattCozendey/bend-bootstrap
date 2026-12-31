import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/again.bend as Ag
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lane_opens.bend as Op
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/marks.bend as Mk
import ../../Machine/proofs/search.bend as Se
import ../../Machine/proofs/start_text.bend as Y
import ./lanes_main.bend as M
import ./lanes_links.bend as Ln
import ./lanes_lane.bend as La
import ./lanes_lane_first.bend as Fs
import ./lanes_lane_known.bend as Kn
import ./lanes_lane_other.bend as Ot

# The variables behind Known
# ==========================
#
# Known of ./lanes_lane.bend says that the code of the start, run once more, changes nothing. For whoever proves a turn: so these variables have these values. It is the way back of ./lanes_lane_known.bend.

def long(d: M.Disp) -> {List.length(&2, U32, M.Vars(d)) == 88n : Nat}:
  match d:
    case M.Disp{_, _, _}:
      {==}

def Known.len(+h: La.Here, +x: Me.St, k: La.Known(h, x)) -> {List.length(&2, U32, C.St.vs(x)) == 88n : Nat}:
  match k:
    case (_, (_, (_, (_, e)))):
      Equal.trans(Nat, List.length(&2, U32, C.St.vs(x)), List.length(&2, U32, M.Vars(La.Here.d(h))), 88n, e, long(La.Here.d(h)))

# ALL VARIABLES ARE THERE
def room(+h: La.Here, +x: Me.St, k: La.Known(h, x)) -> L.Room(C.St.vs(x)):
  Le.room(C.St.vs(x), (%Equal.sym(Nat, List.length(&2, U32, C.St.vs(x)), 88n, Known.len(h, x, k)) : {Nat.is_le(U32.to_nat(G.Vars()), _) == True{} : Bool}; {==}))

# where the lane is
def Where(+l: Nat, +two: Nat, +tn: U32) -> L.Sets():
  [L.Known{G.Me(), Gr.U(l)}, L.Known{G.Base(), Gr.U(Nat.mul(l, Sl.Slice.size(two)))}, L.Known{G.Turns(), tn}, L.Known{Ma.Two(), Gr.U(two)}, L.Known{G.Rel(), Gr.U(Sl.Slice.links(two))}, L.Known{G.On(), 1}]

def Run(+c: Sh.Code, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers) -> Data:
  Ag.Still(c, n, vs, bs)

def rel(+n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +h: Bt.Vars.has(vs, Ma.Two(), Gr.U(two))) -> {Me.Exp.eval(Ma.Add(G.K(128), Ma.Shl(G.V(Ma.Two()), 5)), n, vs, bs) == Some{Gr.U(Sl.Slice.links(two))} : Maybe<&2, U32>}:
  (%Fs.rel(two) : {Me.Exp.eval(Ma.Add(G.K(128), Ma.Shl(G.V(Ma.Two()), 5)), n, vs, bs) == Some{_} : Maybe<&2, U32>}; Kn.rel(n, vs, bs, two, h))

def last(+n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +r: L.Room(vs), +ht: Bt.Vars.has(vs, Ma.Two(), Gr.U(two)), +h: Run(Kn.Fixed.rel(), n, vs, bs)) -> K.P2(Bt.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), Bt.Vars.has(vs, G.On(), 1)):
  +t = Ma.Let(G.On(), G.K(1), Ma.End())
  +p = Ag.still.first(G.Rel(), Ma.Add(G.K(128), Ma.Shl(G.V(Ma.Two()), 5)), t, n, vs, bs, Gr.U(Sl.Slice.links(two)), r, {==}, {==}, {==}, rel(n, vs, bs, two, ht), h)
  +q = Ag.still.first(G.On(), G.K(1), Ma.End(), n, vs, bs, 1, r, {==}, {==}, {==}, {==}, K.p2.snd(Bt.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), Run(t, n, vs, bs), p))
  (K.p2.fst(Bt.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), Run(t, n, vs, bs), p), K.p2.fst(Bt.Vars.has(vs, G.On(), 1), Run(Ma.End(), n, vs, bs), q))

def two.of(+l: Nat, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +tn: U32, +h1: Bt.Vars.has(vs, G.Me(), Gr.U(l)), +h2: Bt.Vars.has(vs, G.Base(), Gr.U(Nat.mul(l, Sl.Slice.size(two)))), +h3: Bt.Vars.has(vs, G.Turns(), tn), +h4: Bt.Vars.has(vs, Ma.Two(), Gr.U(two)), p: K.P2(Bt.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), Bt.Vars.has(vs, G.On(), 1))) ->
    L.Has.all(Where(l, two, tn), vs):
  match p:
    case (h5, h6):
      (h1, (h2, (h3, (h4, (h5, (h6, Unit{}))))))

# LEMMA. tn, two: the words that the host gives (M.Fits)
def placed(+l: Nat, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +tn: U32, +sl: Se.Small(l), +r: L.Room(vs), +c2: {Me.Read(bs, 0, 2) == Some{tn} : Maybe<&2, U32>}, +c4: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +h: Run(La.Fixed.code(), Gr.U(l), vs, bs)) -> L.Has.all(Where(l, two, tn), vs):
  +n = Gr.U(l)
  +s = Gr.U(Nat.mul(l, Sl.Slice.size(two)))
  +p1 = Ag.still.first(G.Me(), Sh.Exp.lane{}, Kn.Fixed.base(), n, vs, bs, n, r, {==}, {==}, {==}, {==}, h)
  +p2 = Ag.still.first(G.Base(), Ma.Mul(Sh.Exp.lane{}, G.Group.pitch()), Kn.Fixed.turns(), n, vs, bs, s, r, {==}, {==}, {==}, Op.base(l, two, vs, bs, sl, c4), K.p2.snd(Bt.Vars.has(vs, G.Me(), n), Run(Kn.Fixed.base(), n, vs, bs), p1))
  +p3 = Ag.still.first(G.Turns(), Sh.Exp.at{0, Ma.K(2)}, Kn.Fixed.two(), n, vs, bs, tn, r, {==}, {==}, {==}, c2, K.p2.snd(Bt.Vars.has(vs, G.Base(), s), Run(Kn.Fixed.turns(), n, vs, bs), p2))
  +p4 = Ag.still.first(Ma.Two(), Sh.Exp.at{3, Ma.K(4)}, Kn.Fixed.rel(), n, vs, bs, Gr.U(two), r, {==}, {==}, {==}, c4, K.p2.snd(Bt.Vars.has(vs, G.Turns(), tn), Run(Kn.Fixed.two(), n, vs, bs), p3))
  +h4 = K.p2.fst(Bt.Vars.has(vs, Ma.Two(), Gr.U(two)), Run(Kn.Fixed.rel(), n, vs, bs), p4)
  two.of(l, vs, bs, two, tn, K.p2.fst(Bt.Vars.has(vs, G.Me(), n), Run(Kn.Fixed.base(), n, vs, bs), p1), K.p2.fst(Bt.Vars.has(vs, G.Base(), s), Run(Kn.Fixed.turns(), n, vs, bs), p2), K.p2.fst(Bt.Vars.has(vs, G.Turns(), tn), Run(Kn.Fixed.two(), n, vs, bs), p3), h4,
    last(n, vs, bs, two, r, h4, K.p2.snd(Bt.Vars.has(vs, Ma.Two(), Gr.U(two)), Run(Kn.Fixed.rel(), n, vs, bs), p4)))

# A lane other than the first one
# -------------------------------

# p: the word of the pieces in the bank that it reads
def Lent(+p: U32) -> L.Sets():
  [L.Known{G.Mode(), G.Mode.none()}, L.Known{G.Aside(), 0}, L.Known{G.Piece(), Y.Pages(p)}]

# LEMMA
def lent(+k: Nat, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +p: U32, +r: L.Room(vs), +hp: {V.Num(Ln.Told(G.At.pieces()), n, vs, bs) == Some{p} : Maybe<&2, U32>}, +h: Run(G.Group.slice(La.Words.code(1n+k)), n, vs, bs)) -> L.Has.all(Lent(p), vs):
  +c2 = G.Group.slice(Ma.Let(G.Piece(), Ot.Piece.exp(), Ma.End()))
  +c1 = G.Group.slice(Ma.Let(G.Aside(), G.K(0), Ma.Let(G.Piece(), Ot.Piece.exp(), Ma.End())))
  +a1 = Ag.still.first(G.Mode(), G.K(G.Mode.none()), c1, n, vs, bs, G.Mode.none(), r, {==}, {==}, {==}, {==}, h)
  +a2 = Ag.still.first(G.Aside(), G.K(0), c2, n, vs, bs, 0, r, {==}, {==}, {==}, {==}, K.p2.snd(Bt.Vars.has(vs, G.Mode(), G.Mode.none()), Run(c1, n, vs, bs), a1))
  +a3 = Ag.still.first(G.Piece(), Mk.X(Ot.Piece.exp()), Ma.End(), n, vs, bs, Y.Pages(p), r, {==}, {==}, {==}, Ot.piece(n, vs, bs, p, hp), K.p2.snd(Bt.Vars.has(vs, G.Aside(), 0), Run(c2, n, vs, bs), a2))
  (K.p2.fst(Bt.Vars.has(vs, G.Mode(), G.Mode.none()), Run(c1, n, vs, bs), a1), (K.p2.fst(Bt.Vars.has(vs, G.Aside(), 0), Run(c2, n, vs, bs), a2), (K.p2.fst(Bt.Vars.has(vs, G.Piece(), Y.Pages(p)), Run(Ma.End(), n, vs, bs), a3), Unit{})))
