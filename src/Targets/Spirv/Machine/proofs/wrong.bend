import Base
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/impl.bend as Sh
import ../impl.bend as Ma
import ../group.bend as G
import ./lets.bend as L
import ./areas.bend as A
import ./areas_eval.bend as V
import ./areas_run.bend as R
import ./areas_then.bend as T
import ./question_no.bend as Qn
import ./wrong_text.bend as X

# Wrong is a computation, up to its question
# ============================================

def Test() -> Sh.Exp:
  Ma.And(Ma.Ne(G.Lent(), G.K(0)), Ma.Eq(Sh.Exp.at{0, G.K(0)}, G.K(6)))

def Away() -> Sh.Code:
  Ma.Put(0, G.K(0), G.K(0), Ma.Let(G.Fail(), G.K(1), Ma.End()))

def Both(+me: U32, +aside: U32, +end: U32) -> U32:
  U32.and(Me.Bit(U32.is_ne(U32.or(me, aside), 0)), Me.Bit(U32.is_eq(end, 6)))

def both(a: Bool, b: Bool) -> {U32.is_ne(U32.and(Me.Bit(a), Me.Bit(b)), 0) == (a && b) : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def asks(+me: U32, +aside: U32, +end: U32, +q: Bool, e: {X.Is.wrong(me, aside, end) == q : Bool}) -> {U32.is_ne(Both(me, aside, end), 0) == q : Bool}:
  Equal.trans(Bool, U32.is_ne(Both(me, aside, end), 0), X.Is.wrong(me, aside, end), q, both(U32.is_ne(U32.or(me, aside), 0), U32.is_eq(end, 6)), e)

def fine() -> A.Areas.fine(X.Areas()):
  (({==}, {==}), (Unit{}, Unit{}))

def sure(+vs: List<&2, U32>, +bs: Mm.Buffers, +s: U32, +me: U32, +aside: U32, +end: U32, +ha: L.Has.all(V.Un(X.Facts(s, me, aside), X.Areas()), vs), al: V.All(X.Words(end), X.Areas(), s, bs)) -> R.Sure(Nil{}, vs, X.Facts(s, me, aside), X.Words(end), bs, X.Areas(), s):
  (ha, ({==}, (V.known(X.Facts(s, me, aside), vs, G.Base(), A.Num{s}, X.Areas(), ha, {==}), al)))

def wrongs() -> X.Wrongs():
  +vs => +bs => +s => +n => +me => +aside => +end => +i => +j => +e => +r => +ha => +al => +mi =>
    +z = {R.State{[V.Fact{G.Fail(), A.Num{1}}], X.Words(0)} : R.State}
    R.go(G.Wrong(), n, Nil{}, vs, X.Facts(s, me, aside), X.Words(end), bs, z, X.Areas(), s, i, j, r, fine(), sure(vs, bs, s, me, aside, end, ha, al), mi,
      T.go.if(True{}, Test(), Away(), Ma.End(), Ma.End(), Nil{}, X.Facts(s, me, aside), X.Words(end), X.Areas(), A.Num{Both(me, aside, end)}, z, z, {==}, asks(me, aside, end, True{}, e), {==}, {==}))

def rights() -> X.Rights():
  +vs => +bs => +s => +n => +me => +aside => +end => +e => +r => +ha => +al =>
    Qn.last(Test(), Away(), n, Nil{}, vs, X.Facts(s, me, aside), X.Words(end), bs, X.Areas(), s, A.Num{Both(me, aside, end)}, r, fine(), sure(vs, bs, s, me, aside, end, ha, al), {==}, asks(me, aside, end, False{}, e))
