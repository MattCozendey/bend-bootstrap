import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/impl.bend as Sh
import ../impl.bend as Ma
import ../group.bend as G
import ./lets.bend as L
import ./areas.bend as A
import ./areas_eval.bend as V
import ./areas_run.bend as R

import ./leave_end_text.bend as X
import ./areas_then.bend as T
import ./still.bend as St

# Leave.end is a computation, after two questions
# ===============================================

def Again() -> Sh.Code:
  G.Hold(G.K(17), G.K(1), Ma.End())

def Frees() -> Sh.Code:
  G.Rec.put(G.V(G.T()), Ma.Add(G.K(6), G.Later()), G.K(1), G.Hold(G.K(17), G.K(0), Ma.Let(G.Ent(), G.K(0), Ma.Let(G.Fc(), G.K(0), Ma.Let(G.Ripe(), G.K(0), Ma.Let(G.Join(), G.K(0), Ma.End()))))))

def Said() -> Sh.Exp:
  G.Rec(G.V(G.T()), Ma.Add(G.K(2), G.V(G.Bank())))

def Told() -> Sh.Exp:
  G.Rec(G.V(G.T()), Ma.Add(G.K(6), G.V(G.Bank())))

def Asks() -> Sh.Code:
  Sh.Code.if{Said(), Again(), G.When(Ma.And(G.Was.here(), Told()), Frees()), Ma.End()}

def parts() -> {G.Leave.end() == Ma.Let(G.T(), G.M(G.Last(0)), Asks()) : Sh.Code}:
  {==}

# what the lane does then
def Act(h: X.Heard, +q: Bool) -> Sh.Code:
  match h:
    case X.Heard.none{}:
      Bool.pick(Sh.Code, q, Frees(), Ma.End())
    case X.Heard.value{}:
      Again()
    case X.Heard.never{}:
      Again()

def last(n: Nat, +links: Nat, +o: Nat, +s: U32, +h: X.Heard, +me: U32, +b: Bool, +lf: Bool, +d: U32, +y: U32, +t: U32, h1: L.Yes(Nat.is_le(1n, n)), h8: L.Yes(Nat.is_le(n, 8n))) -> {V.Sx(G.M(G.Last(0)), Nil{}, X.Facts(s, b, n, me), X.Words(n, b, d, X.Heard.word(h), y, Me.Bit(lf), t), X.Areas(links, o)) == Some{A.Ptr{2n, 0}} : Maybe<&2, A.Val>}:
  match n h1 h8:
    case 0n h1 _:
      K.ff(({V.Sx(G.M(G.Last(0)), Nil{}, X.Facts(s, b, 0n, me), X.Words(0n, b, d, X.Heard.word(h), y, Me.Bit(lf), t), X.Areas(links, o)) == Some{A.Ptr{2n, 0}} : Maybe<&2, A.Val>}), h1)
    case 1n _ _:
      {==}
    case 2n _ _:
      {==}
    case 3n _ _:
      {==}
    case 4n _ _:
      {==}
    case 5n _ _:
      {==}
    case 6n _ _:
      {==}
    case 7n _ _:
      {==}
    case 8n _ _:
      {==}
    case 9n+(+p) _ h8:
      K.ff(({V.Sx(G.M(G.Last(0)), Nil{}, X.Facts(s, b, 9n+p, me), X.Words(9n+p, b, d, X.Heard.word(h), y, Me.Bit(lf), t), X.Areas(links, o)) == Some{A.Ptr{2n, 0}} : Maybe<&2, A.Val>}), h8)

def said(n: Nat, b: Bool, +links: Nat, +o: Nat, +s: U32, +h: X.Heard, +me: U32, +lf: Bool, +d: U32, +y: U32, +t: U32, h1: L.Yes(Nat.is_le(1n, n)), h8: L.Yes(Nat.is_le(n, 8n))) -> {V.Sx(Said(), [V.Fact{G.T(), A.Ptr{2n, 0}}], X.Facts(s, b, n, me), X.Words(n, b, d, X.Heard.word(h), y, Me.Bit(lf), t), X.Areas(links, o)) == Some{A.Num{X.Heard.word(h)}} : Maybe<&2, A.Val>}:
  match n b h1 h8:
    case 0n +b h1 _:
      K.ff(({V.Sx(Said(), [V.Fact{G.T(), A.Ptr{2n, 0}}], X.Facts(s, b, 0n, me), X.Words(0n, b, d, X.Heard.word(h), y, Me.Bit(lf), t), X.Areas(links, o)) == Some{A.Num{X.Heard.word(h)}} : Maybe<&2, A.Val>}), h1)
    case 1n True{} _ _:
      {==}
    case 1n False{} _ _:
      {==}
    case 2n True{} _ _:
      {==}
    case 2n False{} _ _:
      {==}
    case 3n True{} _ _:
      {==}
    case 3n False{} _ _:
      {==}
    case 4n True{} _ _:
      {==}
    case 4n False{} _ _:
      {==}
    case 5n True{} _ _:
      {==}
    case 5n False{} _ _:
      {==}
    case 6n True{} _ _:
      {==}
    case 6n False{} _ _:
      {==}
    case 7n True{} _ _:
      {==}
    case 7n False{} _ _:
      {==}
    case 8n True{} _ _:
      {==}
    case 8n False{} _ _:
      {==}
    case 9n+(+p) +b _ h8:
      K.ff(({V.Sx(Said(), [V.Fact{G.T(), A.Ptr{2n, 0}}], X.Facts(s, b, 9n+p, me), X.Words(9n+p, b, d, X.Heard.word(h), y, Me.Bit(lf), t), X.Areas(links, o)) == Some{A.Num{X.Heard.word(h)}} : Maybe<&2, A.Val>}), h8)

def told(n: Nat, b: Bool, +links: Nat, +o: Nat, +s: U32, +h: X.Heard, +me: U32, +lf: Bool, +d: U32, +y: U32, +t: U32, h1: L.Yes(Nat.is_le(1n, n)), h8: L.Yes(Nat.is_le(n, 8n))) -> {V.Sx(Told(), [V.Fact{G.T(), A.Ptr{2n, 0}}], X.Facts(s, b, n, me), X.Words(n, b, d, X.Heard.word(h), y, Me.Bit(lf), t), X.Areas(links, o)) == Some{A.Num{Me.Bit(lf)}} : Maybe<&2, A.Val>}:
  match n b h1 h8:
    case 0n +b h1 _:
      K.ff(({V.Sx(Told(), [V.Fact{G.T(), A.Ptr{2n, 0}}], X.Facts(s, b, 0n, me), X.Words(0n, b, d, X.Heard.word(h), y, Me.Bit(lf), t), X.Areas(links, o)) == Some{A.Num{Me.Bit(lf)}} : Maybe<&2, A.Val>}), h1)
    case 1n True{} _ _:
      {==}
    case 1n False{} _ _:
      {==}
    case 2n True{} _ _:
      {==}
    case 2n False{} _ _:
      {==}
    case 3n True{} _ _:
      {==}
    case 3n False{} _ _:
      {==}
    case 4n True{} _ _:
      {==}
    case 4n False{} _ _:
      {==}
    case 5n True{} _ _:
      {==}
    case 5n False{} _ _:
      {==}
    case 6n True{} _ _:
      {==}
    case 6n False{} _ _:
      {==}
    case 7n True{} _ _:
      {==}
    case 7n False{} _ _:
      {==}
    case 8n True{} _ _:
      {==}
    case 8n False{} _ _:
      {==}
    case 9n+(+p) +b _ h8:
      K.ff(({V.Sx(Told(), [V.Fact{G.T(), A.Ptr{2n, 0}}], X.Facts(s, b, 9n+p, me), X.Words(9n+p, b, d, X.Heard.word(h), y, Me.Bit(lf), t), X.Areas(links, o)) == Some{A.Num{Me.Bit(lf)}} : Maybe<&2, A.Val>}), h8)

# the state after that, with the answer q
def Fin(+n: Nat, +b: Bool, h: X.Heard, +q: Bool, +lf: Bool, +d: U32, +y: U32, +t: U32) -> R.State:
  match h:
    case X.Heard.none{}:
      R.State{Bool.pick(V.Facts(), q, [V.Fact{G.Join(), A.Num{0}}, V.Fact{G.Ripe(), A.Num{0}}, V.Fact{G.Fc(), A.Num{0}}, V.Fact{G.Ent(), A.Num{0}}, V.Fact{G.T(), A.Ptr{2n, 0}}], [V.Fact{G.T(), A.Ptr{2n, 0}}]), X.Words(n, b, Bool.pick(U32, q, 0, d), 0, y, Me.Bit(lf), Bool.pick(U32, q, 1, t))}
    case X.Heard.value{}:
      R.State{[V.Fact{G.T(), A.Ptr{2n, 0}}], X.Words(n, b, 1, 2, y, Me.Bit(lf), t)}
    case X.Heard.never{}:
      R.State{[V.Fact{G.T(), A.Ptr{2n, 0}}], X.Words(n, b, 1, 3, y, Me.Bit(lf), t)}

def fin(h: X.Heard, +n: Nat, +b: Bool, +me: U32, +w: U32, +lf: Bool, +d: U32, +y: U32, +t: U32) -> {Fin(n, b, h, X.Here(me, w) && lf, lf, d, y, t) == X.After(n, b, h, me, w, lf, d, y, t) : R.State}:
  match h:
    case X.Heard.none{}:
      {==}
    case X.Heard.value{}:
      {==}
    case X.Heard.never{}:
      {==}

def acts(n: Nat, b: Bool, h: X.Heard, q: Bool, +links: Nat, +o: Nat, +s: U32, +me: U32, +lf: Bool, +d: U32, +y: U32, +t: U32, h1: L.Yes(Nat.is_le(1n, n)), h8: L.Yes(Nat.is_le(n, 8n))) -> {R.Go(Act(h, q), [V.Fact{G.T(), A.Ptr{2n, 0}}], X.Facts(s, b, n, me), X.Words(n, b, d, X.Heard.word(h), y, Me.Bit(lf), t), X.Areas(links, o)) == Some{Fin(n, b, h, q, lf, d, y, t)} : Maybe<&2, R.State>}:
  match n b h q h1 h8:
    case 0n +b +h +q h1 _:
      K.ff(({R.Go(Act(h, q), [V.Fact{G.T(), A.Ptr{2n, 0}}], X.Facts(s, b, 0n, me), X.Words(0n, b, d, X.Heard.word(h), y, Me.Bit(lf), t), X.Areas(links, o)) == Some{Fin(0n, b, h, q, lf, d, y, t)} : Maybe<&2, R.State>}), h1)
    case 1n True{} X.Heard.none{} True{} _ _:
      {==}
    case 1n True{} X.Heard.none{} False{} _ _:
      {==}
    case 1n True{} X.Heard.value{} True{} _ _:
      {==}
    case 1n True{} X.Heard.value{} False{} _ _:
      {==}
    case 1n True{} X.Heard.never{} True{} _ _:
      {==}
    case 1n True{} X.Heard.never{} False{} _ _:
      {==}
    case 1n False{} X.Heard.none{} True{} _ _:
      {==}
    case 1n False{} X.Heard.none{} False{} _ _:
      {==}
    case 1n False{} X.Heard.value{} True{} _ _:
      {==}
    case 1n False{} X.Heard.value{} False{} _ _:
      {==}
    case 1n False{} X.Heard.never{} True{} _ _:
      {==}
    case 1n False{} X.Heard.never{} False{} _ _:
      {==}
    case 2n True{} X.Heard.none{} True{} _ _:
      {==}
    case 2n True{} X.Heard.none{} False{} _ _:
      {==}
    case 2n True{} X.Heard.value{} True{} _ _:
      {==}
    case 2n True{} X.Heard.value{} False{} _ _:
      {==}
    case 2n True{} X.Heard.never{} True{} _ _:
      {==}
    case 2n True{} X.Heard.never{} False{} _ _:
      {==}
    case 2n False{} X.Heard.none{} True{} _ _:
      {==}
    case 2n False{} X.Heard.none{} False{} _ _:
      {==}
    case 2n False{} X.Heard.value{} True{} _ _:
      {==}
    case 2n False{} X.Heard.value{} False{} _ _:
      {==}
    case 2n False{} X.Heard.never{} True{} _ _:
      {==}
    case 2n False{} X.Heard.never{} False{} _ _:
      {==}
    case 3n True{} X.Heard.none{} True{} _ _:
      {==}
    case 3n True{} X.Heard.none{} False{} _ _:
      {==}
    case 3n True{} X.Heard.value{} True{} _ _:
      {==}
    case 3n True{} X.Heard.value{} False{} _ _:
      {==}
    case 3n True{} X.Heard.never{} True{} _ _:
      {==}
    case 3n True{} X.Heard.never{} False{} _ _:
      {==}
    case 3n False{} X.Heard.none{} True{} _ _:
      {==}
    case 3n False{} X.Heard.none{} False{} _ _:
      {==}
    case 3n False{} X.Heard.value{} True{} _ _:
      {==}
    case 3n False{} X.Heard.value{} False{} _ _:
      {==}
    case 3n False{} X.Heard.never{} True{} _ _:
      {==}
    case 3n False{} X.Heard.never{} False{} _ _:
      {==}
    case 4n True{} X.Heard.none{} True{} _ _:
      {==}
    case 4n True{} X.Heard.none{} False{} _ _:
      {==}
    case 4n True{} X.Heard.value{} True{} _ _:
      {==}
    case 4n True{} X.Heard.value{} False{} _ _:
      {==}
    case 4n True{} X.Heard.never{} True{} _ _:
      {==}
    case 4n True{} X.Heard.never{} False{} _ _:
      {==}
    case 4n False{} X.Heard.none{} True{} _ _:
      {==}
    case 4n False{} X.Heard.none{} False{} _ _:
      {==}
    case 4n False{} X.Heard.value{} True{} _ _:
      {==}
    case 4n False{} X.Heard.value{} False{} _ _:
      {==}
    case 4n False{} X.Heard.never{} True{} _ _:
      {==}
    case 4n False{} X.Heard.never{} False{} _ _:
      {==}
    case 5n True{} X.Heard.none{} True{} _ _:
      {==}
    case 5n True{} X.Heard.none{} False{} _ _:
      {==}
    case 5n True{} X.Heard.value{} True{} _ _:
      {==}
    case 5n True{} X.Heard.value{} False{} _ _:
      {==}
    case 5n True{} X.Heard.never{} True{} _ _:
      {==}
    case 5n True{} X.Heard.never{} False{} _ _:
      {==}
    case 5n False{} X.Heard.none{} True{} _ _:
      {==}
    case 5n False{} X.Heard.none{} False{} _ _:
      {==}
    case 5n False{} X.Heard.value{} True{} _ _:
      {==}
    case 5n False{} X.Heard.value{} False{} _ _:
      {==}
    case 5n False{} X.Heard.never{} True{} _ _:
      {==}
    case 5n False{} X.Heard.never{} False{} _ _:
      {==}
    case 6n True{} X.Heard.none{} True{} _ _:
      {==}
    case 6n True{} X.Heard.none{} False{} _ _:
      {==}
    case 6n True{} X.Heard.value{} True{} _ _:
      {==}
    case 6n True{} X.Heard.value{} False{} _ _:
      {==}
    case 6n True{} X.Heard.never{} True{} _ _:
      {==}
    case 6n True{} X.Heard.never{} False{} _ _:
      {==}
    case 6n False{} X.Heard.none{} True{} _ _:
      {==}
    case 6n False{} X.Heard.none{} False{} _ _:
      {==}
    case 6n False{} X.Heard.value{} True{} _ _:
      {==}
    case 6n False{} X.Heard.value{} False{} _ _:
      {==}
    case 6n False{} X.Heard.never{} True{} _ _:
      {==}
    case 6n False{} X.Heard.never{} False{} _ _:
      {==}
    case 7n True{} X.Heard.none{} True{} _ _:
      {==}
    case 7n True{} X.Heard.none{} False{} _ _:
      {==}
    case 7n True{} X.Heard.value{} True{} _ _:
      {==}
    case 7n True{} X.Heard.value{} False{} _ _:
      {==}
    case 7n True{} X.Heard.never{} True{} _ _:
      {==}
    case 7n True{} X.Heard.never{} False{} _ _:
      {==}
    case 7n False{} X.Heard.none{} True{} _ _:
      {==}
    case 7n False{} X.Heard.none{} False{} _ _:
      {==}
    case 7n False{} X.Heard.value{} True{} _ _:
      {==}
    case 7n False{} X.Heard.value{} False{} _ _:
      {==}
    case 7n False{} X.Heard.never{} True{} _ _:
      {==}
    case 7n False{} X.Heard.never{} False{} _ _:
      {==}
    case 8n True{} X.Heard.none{} True{} _ _:
      {==}
    case 8n True{} X.Heard.none{} False{} _ _:
      {==}
    case 8n True{} X.Heard.value{} True{} _ _:
      {==}
    case 8n True{} X.Heard.value{} False{} _ _:
      {==}
    case 8n True{} X.Heard.never{} True{} _ _:
      {==}
    case 8n True{} X.Heard.never{} False{} _ _:
      {==}
    case 8n False{} X.Heard.none{} True{} _ _:
      {==}
    case 8n False{} X.Heard.none{} False{} _ _:
      {==}
    case 8n False{} X.Heard.value{} True{} _ _:
      {==}
    case 8n False{} X.Heard.value{} False{} _ _:
      {==}
    case 8n False{} X.Heard.never{} True{} _ _:
      {==}
    case 8n False{} X.Heard.never{} False{} _ _:
      {==}
    case 9n+(+p) +b +h +q _ h8:
      K.ff(({R.Go(Act(h, q), [V.Fact{G.T(), A.Ptr{2n, 0}}], X.Facts(s, b, 9n+p, me), X.Words(9n+p, b, d, X.Heard.word(h), y, Me.Bit(lf), t), X.Areas(links, o)) == Some{Fin(9n+p, b, h, q, lf, d, y, t)} : Maybe<&2, R.State>}), h8)

def lanes(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +o: Nat, +s: U32, +l: U32, +n: Nat, +b: Bool, +h: X.Heard, +me: U32, +w: U32, +lf: Bool, +d: U32, +y: U32, +t: U32, +hw: {V.Num(X.Lanes(), l, vs, bs) == Some{w} : Maybe<&2, U32>}, +fi: A.Areas.fine(X.Areas(links, o)), +r: L.Room(vs), +ha: L.Has.all(V.Un(X.Facts(s, b, n, me), X.Areas(links, o)), vs), +al: V.All(X.Words(n, b, d, X.Heard.word(h), y, Me.Bit(lf), t), X.Areas(links, o), s, bs)) -> {V.Num(X.Lanes(), l, L.Puts(V.Un([V.Fact{G.T(), A.Ptr{2n, 0}}], X.Areas(links, o)), vs), bs) == Some{w} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, V.Num(X.Lanes(), l, L.Puts(V.Un([V.Fact{G.T(), A.Ptr{2n, 0}}], X.Areas(links, o)), vs), bs), Me.Read(bs, 0, U32.add(s, A.Real(A.Wrd{1n, U32.add(0, U32.sub(U32.add(G.At.width(), Me.Bit(b)), s))}, X.Areas(links, o)))), Some{w}, St.word(Ma.Add(G.V(G.Rel()), Ma.Sub(Ma.Add(G.K(G.At.width()), G.V(G.Bank())), G.V(G.Base()))), l, L.Puts(V.Un([V.Fact{G.T(), A.Ptr{2n, 0}}], X.Areas(links, o)), vs), bs, s, A.Real(A.Wrd{1n, U32.add(0, U32.sub(U32.add(G.At.width(), Me.Bit(b)), s))}, X.Areas(links, o)), R.base([V.Fact{G.T(), A.Ptr{2n, 0}}], vs, X.Facts(s, b, n, me), X.Words(n, b, d, X.Heard.word(h), y, Me.Bit(lf), t), bs, X.Areas(links, o), s, r, (ha, ({==}, (V.known(X.Facts(s, b, n, me), vs, G.Base(), A.Num{s}, X.Areas(links, o), ha, {==}), al)))), R.value(Ma.Add(G.V(G.Rel()), Ma.Sub(Ma.Add(G.K(G.At.width()), G.V(G.Bank())), G.V(G.Base()))), l, [V.Fact{G.T(), A.Ptr{2n, 0}}], vs, X.Facts(s, b, n, me), X.Words(n, b, d, X.Heard.word(h), y, Me.Bit(lf), t), bs, X.Areas(links, o), s, A.Wrd{1n, U32.add(0, U32.sub(U32.add(G.At.width(), Me.Bit(b)), s))}, r, fi, (ha, ({==}, (V.known(X.Facts(s, b, n, me), vs, G.Base(), A.Num{s}, X.Areas(links, o), ha, {==}), al))), {==})),
    Equal.trans(Maybe<&2, U32>, Me.Read(bs, 0, U32.add(s, A.Real(A.Wrd{1n, U32.add(0, U32.sub(U32.add(G.At.width(), Me.Bit(b)), s))}, X.Areas(links, o)))), V.Num(X.Lanes(), l, vs, bs), Some{w}, Equal.sym(Maybe<&2, U32>, V.Num(X.Lanes(), l, vs, bs), Me.Read(bs, 0, U32.add(s, A.Real(A.Wrd{1n, U32.add(0, U32.sub(U32.add(G.At.width(), Me.Bit(b)), s))}, X.Areas(links, o)))), St.word(Ma.Add(G.V(G.Rel()), Ma.Sub(Ma.Add(G.K(G.At.width()), G.V(G.Bank())), G.V(G.Base()))), l, vs, bs, s, A.Real(A.Wrd{1n, U32.add(0, U32.sub(U32.add(G.At.width(), Me.Bit(b)), s))}, X.Areas(links, o)), R.base(Nil{}, vs, X.Facts(s, b, n, me), X.Words(n, b, d, X.Heard.word(h), y, Me.Bit(lf), t), bs, X.Areas(links, o), s, r, (ha, ({==}, (V.known(X.Facts(s, b, n, me), vs, G.Base(), A.Num{s}, X.Areas(links, o), ha, {==}), al)))), R.value(Ma.Add(G.V(G.Rel()), Ma.Sub(Ma.Add(G.K(G.At.width()), G.V(G.Bank())), G.V(G.Base()))), l, Nil{}, vs, X.Facts(s, b, n, me), X.Words(n, b, d, X.Heard.word(h), y, Me.Bit(lf), t), bs, X.Areas(links, o), s, A.Wrd{1n, U32.add(0, U32.sub(U32.add(G.At.width(), Me.Bit(b)), s))}, r, fi, (ha, ({==}, (V.known(X.Facts(s, b, n, me), vs, G.Base(), A.Num{s}, X.Areas(links, o), ha, {==}), al))), {==}))), hw))

def test(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +o: Nat, +s: U32, +l: U32, +n: Nat, +b: Bool, +h: X.Heard, +me: U32, +w: U32, +lf: Bool, +d: U32, +y: U32, +t: U32, +h1: L.Yes(Nat.is_le(1n, n)), +h8: L.Yes(Nat.is_le(n, 8n)), +hw: {V.Num(X.Lanes(), l, vs, bs) == Some{w} : Maybe<&2, U32>}, +fi: A.Areas.fine(X.Areas(links, o)), +r: L.Room(vs), +ha: L.Has.all(V.Un(X.Facts(s, b, n, me), X.Areas(links, o)), vs), +al: V.All(X.Words(n, b, d, X.Heard.word(h), y, Me.Bit(lf), t), X.Areas(links, o), s, bs)) -> {V.Num(Ma.And(G.Was.here(), Told()), l, L.Puts(V.Un([V.Fact{G.T(), A.Ptr{2n, 0}}], X.Areas(links, o)), vs), bs) == Some{U32.and(U32.or(Me.Bit(U32.is_eq(me, 0)), Me.Bit(U32.is_lt(me, w))), Me.Bit(lf))} : Maybe<&2, U32>}:
  St.two(Sh.Bin.and{}, G.Was.here(), Told(), l, L.Puts(V.Un([V.Fact{G.T(), A.Ptr{2n, 0}}], X.Areas(links, o)), vs), bs, U32.or(Me.Bit(U32.is_eq(me, 0)), Me.Bit(U32.is_lt(me, w))), Me.Bit(lf),
    St.two(Sh.Bin.or{}, Ma.Eq(G.V(G.Me()), G.K(0)), Ma.Lt(G.V(G.Me()), X.Lanes()), l, L.Puts(V.Un([V.Fact{G.T(), A.Ptr{2n, 0}}], X.Areas(links, o)), vs), bs, Me.Bit(U32.is_eq(me, 0)), Me.Bit(U32.is_lt(me, w)), R.value(Ma.Eq(G.V(G.Me()), G.K(0)), l, [V.Fact{G.T(), A.Ptr{2n, 0}}], vs, X.Facts(s, b, n, me), X.Words(n, b, d, X.Heard.word(h), y, Me.Bit(lf), t), bs, X.Areas(links, o), s, A.Num{Me.Bit(U32.is_eq(me, 0))}, r, fi, (ha, ({==}, (V.known(X.Facts(s, b, n, me), vs, G.Base(), A.Num{s}, X.Areas(links, o), ha, {==}), al))), {==}),
      St.two(Sh.Bin.lt{}, G.V(G.Me()), X.Lanes(), l, L.Puts(V.Un([V.Fact{G.T(), A.Ptr{2n, 0}}], X.Areas(links, o)), vs), bs, me, w, R.value(G.V(G.Me()), l, [V.Fact{G.T(), A.Ptr{2n, 0}}], vs, X.Facts(s, b, n, me), X.Words(n, b, d, X.Heard.word(h), y, Me.Bit(lf), t), bs, X.Areas(links, o), s, A.Num{me}, r, fi, (ha, ({==}, (V.known(X.Facts(s, b, n, me), vs, G.Base(), A.Num{s}, X.Areas(links, o), ha, {==}), al))), {==}), lanes(vs, bs, links, o, s, l, n, b, h, me, w, lf, d, y, t, hw, fi, r, ha, al))),
    R.value(Told(), l, [V.Fact{G.T(), A.Ptr{2n, 0}}], vs, X.Facts(s, b, n, me), X.Words(n, b, d, X.Heard.word(h), y, Me.Bit(lf), t), bs, X.Areas(links, o), s, A.Num{Me.Bit(lf)}, r, fi, (ha, ({==}, (V.known(X.Facts(s, b, n, me), vs, G.Base(), A.Num{s}, X.Areas(links, o), ha, {==}), al))), told(n, b, links, o, s, h, me, lf, d, y, t, h1, h8)))

def yes(a: Bool, b: Bool, c: Bool) -> {U32.is_ne(U32.and(U32.or(Me.Bit(a), Me.Bit(b)), Me.Bit(c)), 0) == (a || b) && c : Bool}:
  match a b c:
    case True{} True{} True{}:
      {==}
    case True{} True{} False{}:
      {==}
    case True{} False{} True{}:
      {==}
    case True{} False{} False{}:
      {==}
    case False{} True{} True{}:
      {==}
    case False{} True{} False{}:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} False{} False{}:
      {==}

# a question whose answer comes from somewhere else
def ask.by(+t: Sh.Exp, +a: Sh.Code, +l: U32, +us: V.Facts(), +vs: List<&2, U32>, +bs: Mm.Buffers, +rs: A.Areas(), +x: U32, +q: Bool, ht: {V.Num(t, l, L.Puts(V.Un(us, rs), vs), bs) == Some{x} : Maybe<&2, U32>}, hq: {U32.is_ne(x, 0) == q : Bool}) ->
    {R.Run(G.When(t, a), l, us, vs, bs, rs) == R.Run(Bool.pick(Sh.Code, q, a, Ma.End()), l, us, vs, bs, rs) : Maybe<&2, Me.St>}:
  +ws = L.Puts(V.Un(us, rs), vs)
  %Equal.sym(Maybe<&2, U32>, V.Num(t, l, ws, bs), Some{x}, ht) : {Maybe.bind(&2, U32, Me.St, _, x => T.Goes(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), T.Code(a, l, ws, bs), T.Code(Ma.End(), l, ws, bs)), Ma.End(), l)) == T.Code(Bool.pick(Sh.Code, q, a, Ma.End()), l, ws, bs) : Maybe<&2, Me.St>}
  %Equal.sym(Bool, U32.is_ne(x, 0), q, hq) : {T.Goes(Bool.pick(Maybe<&2, Me.St>, _, T.Code(a, l, ws, bs), T.Code(Ma.End(), l, ws, bs)), Ma.End(), l) == T.Code(Bool.pick(Sh.Code, q, a, Ma.End()), l, ws, bs) : Maybe<&2, Me.St>}
  Equal.trans(Maybe<&2, Me.St>, T.Goes(Bool.pick(Maybe<&2, Me.St>, q, T.Code(a, l, ws, bs), T.Code(Ma.End(), l, ws, bs)), Ma.End(), l), Bool.pick(Maybe<&2, Me.St>, q, T.Code(a, l, ws, bs), T.Code(Ma.End(), l, ws, bs)), T.Code(Bool.pick(Sh.Code, q, a, Ma.End()), l, ws, bs), T.whole(Bool.pick(Maybe<&2, Me.St>, q, T.Code(a, l, ws, bs), T.Code(Ma.End(), l, ws, bs))), T.either(q, a, Ma.End(), l, ws, bs))

def next(h: X.Heard, +me: U32, +w: U32, +lf: Bool, +l: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +o: Nat, e: {R.Run(G.When(Ma.And(G.Was.here(), Told()), Frees()), l, [V.Fact{G.T(), A.Ptr{2n, 0}}], vs, bs, X.Areas(links, o)) == R.Run(Bool.pick(Sh.Code, X.Here(me, w) && lf, Frees(), Ma.End()), l, [V.Fact{G.T(), A.Ptr{2n, 0}}], vs, bs, X.Areas(links, o)) : Maybe<&2, Me.St>}) ->
    {R.Run(Bool.pick(Sh.Code, U32.is_ne(X.Heard.word(h), 0), Again(), G.When(Ma.And(G.Was.here(), Told()), Frees())), l, [V.Fact{G.T(), A.Ptr{2n, 0}}], vs, bs, X.Areas(links, o)) == R.Run(Act(h, X.Here(me, w) && lf), l, [V.Fact{G.T(), A.Ptr{2n, 0}}], vs, bs, X.Areas(links, o)) : Maybe<&2, Me.St>}:
  match h:
    case X.Heard.none{}:
      e
    case X.Heard.value{}:
      {==}
    case X.Heard.never{}:
      {==}

def all(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +o: Nat, +s: U32, +l: U32, +n: Nat, +b: Bool, +h: X.Heard, +me: U32, +w: U32, +lf: Bool, +d: U32, +y: U32, +t: U32, +h1: L.Yes(Nat.is_le(1n, n)), +h8: L.Yes(Nat.is_le(n, 8n)), +hw: {V.Num(X.Lanes(), l, vs, bs) == Some{w} : Maybe<&2, U32>}, +fi: A.Areas.fine(X.Areas(links, o)), +r: L.Room(vs), +ha: L.Has.all(V.Un(X.Facts(s, b, n, me), X.Areas(links, o)), vs), +al: V.All(X.Words(n, b, d, X.Heard.word(h), y, Me.Bit(lf), t), X.Areas(links, o), s, bs)) -> {Me.Code.run(G.Group.slice(G.Leave.end()), l, 0, 0, vs, bs) == R.Run(Act(h, X.Here(me, w) && lf), l, [V.Fact{G.T(), A.Ptr{2n, 0}}], vs, bs, X.Areas(links, o)) : Maybe<&2, Me.St>}:
  %Equal.sym(Sh.Code, G.Leave.end(), Ma.Let(G.T(), G.M(G.Last(0)), Asks()), parts()) : {T.Code(_, l, vs, bs) == R.Run(Act(h, X.Here(me, w) && lf), l, [V.Fact{G.T(), A.Ptr{2n, 0}}], vs, bs, X.Areas(links, o)) : Maybe<&2, Me.St>}
  Equal.trans(Maybe<&2, Me.St>, R.Run(Ma.Let(G.T(), G.M(G.Last(0)), Asks()), l, Nil{}, vs, bs, X.Areas(links, o)), R.Run(Asks(), l, [V.Fact{G.T(), A.Ptr{2n, 0}}], vs, bs, X.Areas(links, o)), R.Run(Act(h, X.Here(me, w) && lf), l, [V.Fact{G.T(), A.Ptr{2n, 0}}], vs, bs, X.Areas(links, o)),
    St.set(G.T(), G.M(G.Last(0)), Asks(), l, Nil{}, vs, X.Facts(s, b, n, me), X.Words(n, b, d, X.Heard.word(h), y, Me.Bit(lf), t), bs, X.Areas(links, o), s, A.Ptr{2n, 0}, r, fi, (ha, ({==}, (V.known(X.Facts(s, b, n, me), vs, G.Base(), A.Num{s}, X.Areas(links, o), ha, {==}), al))), last(n, links, o, s, h, me, b, lf, d, y, t, h1, h8)),
    Equal.trans(Maybe<&2, Me.St>, R.Run(Asks(), l, [V.Fact{G.T(), A.Ptr{2n, 0}}], vs, bs, X.Areas(links, o)), R.Run(Bool.pick(Sh.Code, U32.is_ne(X.Heard.word(h), 0), Again(), G.When(Ma.And(G.Was.here(), Told()), Frees())), l, [V.Fact{G.T(), A.Ptr{2n, 0}}], vs, bs, X.Areas(links, o)), R.Run(Act(h, X.Here(me, w) && lf), l, [V.Fact{G.T(), A.Ptr{2n, 0}}], vs, bs, X.Areas(links, o)),
      T.ask(Said(), Again(), G.When(Ma.And(G.Was.here(), Told()), Frees()), l, [V.Fact{G.T(), A.Ptr{2n, 0}}], vs, X.Facts(s, b, n, me), X.Words(n, b, d, X.Heard.word(h), y, Me.Bit(lf), t), bs, X.Areas(links, o), s, A.Num{X.Heard.word(h)}, r, fi, (ha, ({==}, (V.known(X.Facts(s, b, n, me), vs, G.Base(), A.Num{s}, X.Areas(links, o), ha, {==}), al))), said(n, b, links, o, s, h, me, lf, d, y, t, h1, h8)),
      next(h, me, w, lf, l, vs, bs, links, o, ask.by(Ma.And(G.Was.here(), Told()), Frees(), l, [V.Fact{G.T(), A.Ptr{2n, 0}}], vs, bs, X.Areas(links, o), U32.and(U32.or(Me.Bit(U32.is_eq(me, 0)), Me.Bit(U32.is_lt(me, w))), Me.Bit(lf)), X.Here(me, w) && lf, test(vs, bs, links, o, s, l, n, b, h, me, w, lf, d, y, t, h1, h8, hw, fi, r, ha, al), yes(U32.is_eq(me, 0), U32.is_lt(me, w), lf)))))

def leaves.of(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +o: Nat, +s: U32, +l: U32, +n: Nat, +b: Bool, +h: X.Heard, +me: U32, +w: U32, +lf: Bool, +d: U32, +y: U32, +t: U32, +v: U32, +j: U32, +h1: L.Yes(Nat.is_le(1n, n)), +h8: L.Yes(Nat.is_le(n, 8n)), +hw: {V.Num(X.Lanes(), l, vs, bs) == Some{w} : Maybe<&2, U32>}, +fi: A.Areas.fine(X.Areas(links, o)), +r: L.Room(vs), +ha: L.Has.all(V.Un(X.Facts(s, b, n, me), X.Areas(links, o)), vs), +al: V.All(X.Words(n, b, d, X.Heard.word(h), y, Me.Bit(lf), t), X.Areas(links, o), s, bs), +mi: R.Miss(X.Words(n, b, d, X.Heard.word(h), y, Me.Bit(lf), t), X.Areas(links, o), s, v, j)) -> R.Ends(Me.Code.run(G.Group.slice(G.Leave.end()), l, 0, 0, vs, bs), X.After(n, b, h, me, w, lf, d, y, t), vs, X.Facts(s, b, n, me), bs, X.Areas(links, o), s, v, j):
  %fin(h, n, b, me, w, lf, d, y, t) : R.Ends(Me.Code.run(G.Group.slice(G.Leave.end()), l, 0, 0, vs, bs), _, vs, X.Facts(s, b, n, me), bs, X.Areas(links, o), s, v, j)
  T.on.end(Me.Code.run(G.Group.slice(G.Leave.end()), l, 0, 0, vs, bs), Act(h, X.Here(me, w) && lf), R.State{[V.Fact{G.T(), A.Ptr{2n, 0}}], X.Words(n, b, d, X.Heard.word(h), y, Me.Bit(lf), t)}, Fin(n, b, h, X.Here(me, w) && lf, lf, d, y, t), l, vs, X.Facts(s, b, n, me), bs, X.Areas(links, o), s, v, j, r, fi, acts(n, b, h, X.Here(me, w) && lf, links, o, s, me, lf, d, y, t, h1, h8),
    (bs, (all(vs, bs, links, o, s, l, n, b, h, me, w, lf, d, y, t, h1, h8, hw, fi, r, ha, al), ((ha, ({==}, (V.known(X.Facts(s, b, n, me), vs, G.Base(), A.Num{s}, X.Areas(links, o), ha, {==}), al))), (mi, ({==}, {==}))))))

def leaves() -> X.Leaves():
  +vs => +bs => +links => +o => +s => +l => +n => +b => +h => +me => +w => +lf => +d => +y => +t => +v => +j => +h1 => +h8 => +hw => +fi => +r => +ha => +al => +mi => leaves.of(vs, bs, links, o, s, l, n, b, h, me, w, lf, d, y, t, v, j, h1, h8, hw, fi, r, ha, al, mi)
