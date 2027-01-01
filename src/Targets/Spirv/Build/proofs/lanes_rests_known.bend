# What a lane from 1 on knows, from its variables
# ===============================================
#
# Known and Lo.code of ./lanes_lane.bend say that code, run once more, changes nothing. Here they come from the values of the variables (Where of ./lanes_lane_vars.bend, and Lent), for any memory that has the words that this code reads.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/again.bend as Ag
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/decides.bend as De
import ../../Machine/proofs/decides_text.bend as Dt
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lane_opens.bend as Op
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/marks.bend as Mk
import ../../Machine/proofs/search.bend as Se
import ../../Machine/proofs/start_text.bend as Y
import ./lanes_lane.bend as La
import ./lanes_left_facts.bend as Fa
import ./lanes_lane_first.bend as Fs
import ./lanes_lane_known.bend as Kn
import ./lanes_lane_other.bend as Ot
import ./lanes_lane_vars.bend as Lv
import ./lanes_links.bend as Ln
import ./lanes_main.bend as M
import ./lanes_now.bend as N
import ./lanes_state.bend as S

def Xs() -> Data:
  List<&2, U32>

def At(+l: Nat, +two: Nat) -> U32:
  Gr.U(Nat.mul(l, Sl.Slice.size(two)))

# b: the bank that it reads. p: the word of the pieces there
def Lent(+l: Nat, +b: Bool, +p: U32) -> L.Sets():
  [L.Known{G.Bank(), Me.Bit(b)}, L.Known{G.Mode(), G.Mode.none()}, L.Known{G.Aside(), 0}, L.Known{G.Piece(), Y.Pages(p)}, L.Known{G.Lo(), Dt.Low(p, Gr.U(l), Y.Pages(p))}]

# Me, Base, Turns, Two, Rel and On
def fixed(+l: Nat, +two: Nat, +tn: U32, +vs: Xs(), +bs: Mm.Buffers, +sl: Se.Small(l), +c2: {Me.Read(bs, 0, 2) == Some{tn} : Maybe<&2, U32>}, +c4: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, h: L.Has.all(Lv.Where(l, two, tn), vs)) -> Ag.Still(La.Fixed.code(), Gr.U(l), vs, bs):
  match h:
    case Tuple{+a, Tuple{+b, Tuple{+c, Tuple{+d, Tuple{+e, Tuple{+f, _}}}}}}:
      +n = Gr.U(l)
      Ag.still.set(G.Me(), Sh.Exp.lane{}, Kn.Fixed.base(), n, vs, bs, n, {==}, a,
        Ag.still.set(G.Base(), Ma.Mul(Sh.Exp.lane{}, G.Group.pitch()), Kn.Fixed.turns(), n, vs, bs, At(l, two), Op.base(l, two, vs, bs, sl, c4), b,
          Ag.still.set(G.Turns(), Sh.Exp.at{0, Ma.K(2)}, Kn.Fixed.two(), n, vs, bs, tn, c2, c,
            Ag.still.set(Ma.Two(), Sh.Exp.at{3, Ma.K(4)}, Kn.Fixed.rel(), n, vs, bs, Gr.U(two), c4, d,
              Ag.still.set(G.Rel(), Ma.Add(G.K(128), Ma.Shl(G.V(Ma.Two()), 5)), Ma.Let(G.On(), G.K(1), Ma.End()), n, vs, bs, Gr.U(Sl.Slice.links(two)), Lv.rel(n, vs, bs, two, d), e,
                Ag.still.set(G.On(), G.K(1), Ma.End(), n, vs, bs, 1, {==}, f, {==}))))))

def rel(+two: Nat, +vs: Xs(), h: Bt.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two)))) -> Bt.Vars.has(vs, G.Rel(), A.Real(A.Wrd{1n, 0}, Y.Areas(two))):
  %Equal.sym(U32, A.Real(A.Wrd{1n, 0}, Y.Areas(two)), Gr.U(Sl.Slice.links(two)), Fs.rel(two)) : Bt.Vars.has(vs, G.Rel(), _)
  h

def pieces(+l: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +vs: Xs(), +bs: Mm.Buffers, +r: L.Room(vs), +fi: A.Areas.fine(Y.Areas(two)), +hp: S.Link.is(bs, two, U32.add(G.At.pieces(), Me.Bit(b)), p), h: L.Has.all(Lv.Where(l, two, tn), vs), g: L.Has.all(Lent(l, b, p), vs)) -> {V.Num(Ln.Told(G.At.pieces()), Gr.U(l), vs, bs) == Some{p} : Maybe<&2, U32>}:
  match h g:
    case Tuple{_, Tuple{+hb, Tuple{_, Tuple{_, Tuple{+hr, _}}}}} Tuple{+hk, _}:
      Ln.told(G.At.pieces(), vs, bs, two, Y.Halves(two), At(l, two), Gr.U(l), b, p, Ln.halves(two), fi, r, (rel(two, vs, hr), (hb, (hk, Unit{}))), hp)

def words(+k: Nat, +vs: Xs(), +bs: Mm.Buffers, +b: Bool, +p: U32, +hp: {V.Num(Ln.Told(G.At.pieces()), Gr.U(1n+k), vs, bs) == Some{p} : Maybe<&2, U32>}, g: L.Has.all(Lent(1n+k, b, p), vs)) -> Ag.Still(G.Group.slice(La.Words.code(1n+k)), Gr.U(1n+k), vs, bs):
  match g:
    case Tuple{_, Tuple{+h1, Tuple{+h2, Tuple{+h3, _}}}}:
      +n = Gr.U(1n+k)
      Ag.still.set(G.Mode(), G.K(G.Mode.none()), G.Group.slice(Ma.Let(G.Aside(), G.K(0), Ma.Let(G.Piece(), Ot.Piece.exp(), Ma.End()))), n, vs, bs, G.Mode.none(), {==}, h1,
        Ag.still.set(G.Aside(), G.K(0), G.Group.slice(Ma.Let(G.Piece(), Ot.Piece.exp(), Ma.End())), n, vs, bs, 0, {==}, h2,
          Ag.still.set(G.Piece(), Mk.X(Ot.Piece.exp()), Ma.End(), n, vs, bs, Y.Pages(p), Ot.piece(n, vs, bs, p, hp), h3, {==})))

def lo(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +vs: Xs(), +bs: Mm.Buffers, +hp: S.Link.is(bs, two, U32.add(G.At.pieces(), Me.Bit(b)), p), h: L.Has.all(Lv.Where(1n+k, two, tn), vs), g: L.Has.all(Lent(1n+k, b, p), vs)) -> Ag.Still(G.Group.slice(La.Lo.code(1n+k)), Gr.U(1n+k), vs, bs):
  match h g:
    case Tuple{+ha, Tuple{+hb, Tuple{_, Tuple{_, Tuple{+hr, _}}}}} Tuple{+hk, Tuple{_, Tuple{_, Tuple{+hc, Tuple{+hl, _}}}}}:
      +n = Gr.U(1n+k)
      +x = Dt.Low(p, n, Y.Pages(p))
      %L.with.self(vs, G.Lo(), 0, x, hl) : {La.Run(G.Group.slice(La.Lo.code(1n+k)), n, Me.St{vs, bs}) == Some{Me.St{_, bs}} : Maybe<&2, Me.St>}
      De.low(Y.Halves(two), At(1n+k, two), n, b, n, Y.Pages(p), p, vs, bs, (ha, (hc, (rel(two, vs, hr), (hb, (hk, Unit{}))))), Fa.said(two, b, bs, G.At.pieces(), p, hp))

def join(+h: La.Here, +x: Me.St, +a: La.Holds(La.Fixed.code(), La.Here.n(h), x), g: Gc.And(La.Stays(La.Words.code(La.Here.l(h)), La.Here.n(h), x), La.Stays(La.Lo.code(La.Here.l(h)), La.Here.n(h), x)), +hb: La.Var(x, G.Bank(), N.Other(La.Turn.r(La.Here.t(h)))), +hv: La.Var(x, G.Vars(), Gr.U(M.Turn.w(La.Here.t(h)))), +hn: {List.length(&2, U32, C.St.vs(x)) == List.length(&2, U32, M.Vars(La.Here.d(h))) : Nat}) ->
    Gc.And(La.Known(h, x), La.Stays(La.Lo.code(La.Here.l(h)), La.Here.n(h), x)):
  (+w, +o) = g
  ((a, (w, (hb, (hv, hn)))), o)

# LEMMA
def known(+h: La.Here, +k: Nat, +tn: U32, +b: Bool, +p: U32, +vs: Xs(), +bs: Mm.Buffers, +e: {La.Here.l(h) == 1n+k : Nat}, +sl: Se.Small(1n+k), +r: L.Room(vs), +fi: A.Areas.fine(Y.Areas(La.Here.two(h))), +c2: {Me.Read(bs, 0, 2) == Some{tn} : Maybe<&2, U32>}, +c4: {Me.Read(bs, 3, 4) == Some{Gr.U(La.Here.two(h))} : Maybe<&2, U32>},
    +hp: S.Link.is(bs, La.Here.two(h), U32.add(G.At.pieces(), Me.Bit(b)), p), +w: L.Has.all(Lv.Where(1n+k, La.Here.two(h), tn), vs), +g: L.Has.all(Lent(1n+k, b, p), vs), +hb: Bt.Vars.has(vs, G.Bank(), N.Other(La.Turn.r(La.Here.t(h)))), +hv: Bt.Vars.has(vs, G.Vars(), Gr.U(M.Turn.w(La.Here.t(h)))), +hn: {List.length(&2, U32, vs) == List.length(&2, U32, M.Vars(La.Here.d(h))) : Nat}) ->
    Gc.And(La.Known(h, Me.St{vs, bs}), La.Stays(La.Lo.code(La.Here.l(h)), La.Here.n(h), Me.St{vs, bs})):
  +x = {Me.St{vs, bs} : Me.St}
  +two = La.Here.two(h)
  +ls = {(words(k, vs, bs, b, p, pieces(1n+k, two, tn, b, p, vs, bs, r, fi, hp, w, g), g), lo(k, two, tn, b, p, vs, bs, hp, w, g)) : Gc.And(La.Stays(La.Words.code(1n+k), Gr.U(1n+k), x), La.Stays(La.Lo.code(1n+k), Gr.U(1n+k), x))}
  +fx = {fixed(1n+k, two, tn, vs, bs, sl, c2, c4, w) : La.Holds(La.Fixed.code(), Gr.U(1n+k), x)}
  +ef = {Equal.sym(Nat, La.Here.l(h), 1n+k, e) : {1n+k == La.Here.l(h) : Nat}}
  join(h, x, (%ef : La.Holds(La.Fixed.code(), Gr.U(_), x); fx), (%ef : Gc.And(La.Stays(La.Words.code(_), Gr.U(_), x), La.Stays(La.Lo.code(_), Gr.U(_), x)); ls), hb, hv, hn)
