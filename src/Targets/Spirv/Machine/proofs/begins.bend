import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as G
import ./group.bend as Sl
import ./assign.bend as A
import ./board_text.bend as Bt
import ./search.bend as S
import ./lets.bend as L
import ./places.bend as P
import ./words_board.bend as Wb

# Which lanes count
# =================

def Xs() -> Data:
  List<&2, U32>

def X(e: Sh.Exp) -> Sh.Exp:
  Ma.Lane.exp(~(b => i => G.Group.index(b, i)), e)

def Known(+l: Nat, +two: Nat, +b: Bool) -> L.Sets():
  [L.Known{G.Base(), Gr.U(Nat.mul(l, Sl.Slice.size(two)))}, L.Known{G.Rel(), Gr.U(Sl.Slice.links(two))}, L.Known{G.Bank(), Me.Bit(b)}, L.Known{Ma.Run(), 1}]

def E1() -> Sh.Exp:
  X(G.First(Ma.Add(G.K(G.At.width()), G.V(G.Bank()))))

def E2() -> Sh.Exp:
  G.Pick(Ma.Lt(G.Width(), G.V(G.J())), G.Width(), G.V(G.J()))

def Clear() -> Sh.Code:
  Ma.Let(G.T2(), G.K(0), Ma.Let(G.U0(), G.K(0), Ma.Let(G.Stage(), G.K(1), Ma.Let(G.FL(), G.K(0), Ma.Let(G.FH(), G.K(0), Ma.Let(G.OL(), G.K(0), Ma.Let(G.OH(), G.K(0), Ma.Let(G.PL(), G.K(0), Ma.Let(G.PH(), G.K(0), Ma.Let(G.QL(), G.K(0), Ma.Let(G.QH(), G.K(0), Ma.End())))))))))))

def Then() -> Sh.Code:
  Ma.Let(G.J(), E2(), Clear())

def Code() -> Sh.Code:
  Ma.Let(G.J(), E1(), Then())

def code.is() -> {Code() == G.Group.slice(G.Board.begin()) : Sh.Code}:
  {==}

def width(b: Bool) -> {U32.add(82, Me.Bit(b)) == Gr.U(Nat.add(82n, A.One(b))) : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def e1(+n: U32, +vs: Xs(), +bs: Mm.Buffers, +l: Nat, +two: Nat, +b: Bool, +u: U32, h: Bt.Slot.is(bs, two, 0n, Nat.add(82n, A.One(b)), u)) -> {L.Ev(E1(), n, Known(l, two, b), vs, bs) == Some{u} : Maybe<&2, U32>}:
  +base = Gr.U(Nat.mul(l, Sl.Slice.size(two)))
  %Equal.sym(U32, U32.add(82, Me.Bit(b)), Gr.U(Nat.add(82n, A.One(b))), width(b)) : {Me.Read(bs, 0, P.First(base, two, _)) == Some{u} : Maybe<&2, U32>}
  P.read.at(bs, P.First(base, two, Gr.U(Nat.add(82n, A.One(b)))), P.At(0n, two, Nat.add(82n, A.One(b))), u, P.first(base, two, Nat.add(82n, A.One(b))), h)

def Least(+m: Maybe<&2, U32>, +j: U32) -> Maybe<&2, U32>:
  Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, m, a => Some{Me.Bit(U32.is_lt(a, j))}), +a => Maybe.bind(&2, U32, U32, m, b => Some{Me.Pick(a, b, j)}))

def least.is(+n: U32, +vs: Xs(), +bs: Mm.Buffers, +l: Nat, +two: Nat, +b: Bool, +u: U32) -> {L.Ev(E2(), n, Con{L.Known{G.J(), u}, Known(l, two, b)}, vs, bs) == Least(Me.At(U32, vs, G.Vars(), 0), u) : Maybe<&2, U32>}:
  {==}

def e2(+n: U32, +vs: Xs(), +bs: Mm.Buffers, +l: Nat, +two: Nat, +b: Bool, +u: Nat, +w: Nat, +su: S.Small(u), +sw: S.Small(w), +h: Bt.Vars.has(vs, G.Vars(), Gr.U(w))) ->
    {L.Ev(E2(), n, Con{L.Known{G.J(), Gr.U(u)}, Known(l, two, b)}, vs, bs) == Some{Gr.U(Nat.min(u, w))} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, L.Ev(E2(), n, Con{L.Known{G.J(), Gr.U(u)}, Known(l, two, b)}, vs, bs), Least(Me.At(U32, vs, G.Vars(), 0), Gr.U(u)), least.is(n, vs, bs, l, two, b, Gr.U(u))) : {_ == Some{Gr.U(Nat.min(u, w))} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, G.Vars(), 0), Some{Gr.U(w)}, h) : {Least(_, Gr.U(u)) == Some{Gr.U(Nat.min(u, w))} : Maybe<&2, U32>}
  Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, Me.Pick(Me.Bit(U32.is_lt(Gr.U(w), Gr.U(u))), Gr.U(w), Gr.U(u)), Gr.U(Nat.min(u, w)), Wb.least(w, u, sw, su))

def New(+u: U32, +m: U32) -> L.Sets():
  [L.Known{G.QH(), 0}, L.Known{G.QL(), 0}, L.Known{G.PH(), 0}, L.Known{G.PL(), 0}, L.Known{G.OH(), 0}, L.Known{G.OL(), 0}, L.Known{G.FH(), 0}, L.Known{G.FL(), 0}, L.Known{G.Stage(), 1}, L.Known{G.U0(), 0}, L.Known{G.T2(), 0}, L.Known{G.J(), m}, L.Known{G.J(), u}]

def begins.of(+vs: Xs(), +bs: Mm.Buffers, +l: Nat, +two: Nat, +b: Bool, +u: Nat, +w: Nat, +r: L.Room(vs), +kn: L.Has.all(Known(l, two, b), vs), +su: S.Small(u), +sw: S.Small(w), +hw: Bt.Vars.has(vs, G.Vars(), Gr.U(w)), +hu: Bt.Slot.is(bs, two, 0n, Nat.add(82n, A.One(b)), Gr.U(u))) ->
    Sigma<Xs(), ws => {Me.Code.run(G.Group.slice(G.Board.begin()), Gr.U(l), 0, 0, vs, bs) == Some{Me.St{ws, bs}} : Maybe<&2, Me.St>} & Bt.Cleared(ws) & Bt.Vars.has(ws, G.J(), Gr.U(Nat.min(u, w))) & Bt.Vars.but(Con{G.J(), Bt.Read.vars()}, vs, ws)>:
  +n = Gr.U(l)
  +kk = Known(l, two, b)
  +m = Gr.U(Nat.min(u, w))
  +u1 : L.Sets() = Con{L.Known{G.J(), Gr.U(u)}, kk}
  +u2 : L.Sets() = Con{L.Known{G.J(), m}, u1}
  +us = L.And.more(New(Gr.U(u), m), kk)
  (L.Puts(us, vs), ((%code.is() : {Me.Code.run(_, n, 0, 0, vs, bs) == Some{Me.St{L.Puts(us, vs), bs}} : Maybe<&2, Me.St>};
      %L.selfs(kk, vs, kn) : {Me.Code.run(Code(), n, 0, 0, _, bs) == Some{Me.St{L.Puts(us, vs), bs}} : Maybe<&2, Me.St>};
      Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Code(), n, 0, 0, L.Puts(kk, vs), bs), Me.Code.run(Then(), n, 0, 0, L.Puts(u1, vs), bs), Some{Me.St{L.Puts(us, vs), bs}}, L.set(G.J(), E1(), Then(), n, kk, vs, bs, Gr.U(u), r, {==}, e1(n, vs, bs, l, two, b, Gr.U(u), hu)),
        Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Then(), n, 0, 0, L.Puts(u1, vs), bs), Me.Code.run(Clear(), n, 0, 0, L.Puts(u2, vs), bs), Some{Me.St{L.Puts(us, vs), bs}}, L.set(G.J(), E2(), Clear(), n, u1, vs, bs, m, r, {==}, e2(n, vs, bs, l, two, b, u, w, su, sw, hw)),
          L.row(Clear(), n, u2, vs, bs, us, r, {==}, {==}, {==})))),
    (((L.knows(us, vs, G.T2(), 0, r, {==}, {==}), (L.knows(us, vs, G.U0(), 0, r, {==}, {==}), L.knows(us, vs, G.Stage(), 1, r, {==}, {==}))), (L.knows(us, vs, G.FL(), 0, r, {==}, {==}), (L.knows(us, vs, G.FH(), 0, r, {==}, {==}),
      (L.knows(us, vs, G.OL(), 0, r, {==}, {==}), (L.knows(us, vs, G.OH(), 0, r, {==}, {==}), (L.knows(us, vs, G.PL(), 0, r, {==}, {==}), (L.knows(us, vs, G.PH(), 0, r, {==}, {==}), (L.knows(us, vs, G.QL(), 0, r, {==}, {==}),
        (L.knows(us, vs, G.QH(), 0, r, {==}, {==}), L.knows(us, vs, Ma.Run(), 1, r, {==}, {==})))))))))),
      (L.knows(us, vs, G.J(), m, r, {==}, {==}), L.but.known(New(Gr.U(u), m), kk, Con{G.J(), Bt.Read.vars()}, vs, r, kn, {==}, {==})))))

def known(+vs: Xs(), +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +e: U32, k: Bt.Knows(vs, bs, two, l, b, e), ru: Bt.Vars.has(vs, Ma.Run(), 1)) -> K.P2(L.Room(vs), L.Has.all(Known(l, two, b), vs)):
  match k:
    case (r, (_, (ba, (re, (_, (bk, _)))))):
      (r, (ba, (re, (bk, (ru, Unit{})))))

def begins() -> Bt.Begins():
  +vs => +bs => +two => +l => +b => +e => +w => +u => hw => hu => k => +vw => ru => sl =>
    (+c = known(vs, bs, two, l, b, e, k, ru);
     begins.of(vs, bs, l, two, b, u, w, K.p2.fst(L.Room(vs), L.Has.all(Known(l, two, b), vs), c), K.p2.snd(L.Room(vs), L.Has.all(Known(l, two, b), vs), c), K.le.trans(u, 64n, 448n, hu, {==}), K.le.trans(w, 64n, 448n, hw, {==}), vw, sl))
