# lanes: the pass in which the first lane gets ready for the pieces
# =================================================================
#
# A jump to a function that is known does more than the jump when the first lane is to make pieces (Bare and Soon of ../../Machine/group.bend). Here: the rest of such a pass is Pieces.want, and then the end of the pass. What Pieces.want does is in
# ../../Machine/proofs/pieces_text.bend, Wants.

import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/marks.bend as Mx
import ./lanes_ground.bend as Eg

# the lane shows its cells and offers its calls, or has no room for it
def Show.code() -> Sh.Code:
  Sh.Code.if{G.Roomy(), G.Seq(G.Each(~(i => G.Record(i)), G.Entries(), 0), G.Seq(G.Show(), Ma.Let(G.Ripe(), G.V(G.Ent()), G.Tops()))), G.Short(), Ma.End()}

def Offer.code() -> Sh.Code:
  Sh.Code.if{G.Bare(), G.Pieces.want(G.V(G.KF())), Show.code(), Ma.End()}

def Soon.code() -> Sh.Code:
  Sh.Code.if{G.Soon(), Offer.code(), Ma.End(), Ma.End()}

def Known.code() -> Sh.Code:
  Sh.Code.if{G.Due(), G.Halt(G.V(G.KF())), Soon.code(), Ma.End()}

# what comes for a function that is known, as Jumps has it
def Due.code() -> Sh.Code:
  Sh.Code.if{G.V(G.Goes()), Known.code(), Ma.End(), Ma.End()}

def text() -> {Due.code() == G.When(G.V(G.Goes()), Sh.Code.if{G.Due(), G.Halt(G.V(G.KF())), G.When(G.Soon(), Sh.Code.if{G.Bare(), G.Pieces.want(G.V(G.KF())), Show.code(), Ma.End()}), Ma.End()}) : Sh.Code}:
  {==}

def Yes(+e: Sh.Exp, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers) -> Data:
  Hp.Ex(U32, x => Gc.And({V.Num(e, n, vs, bs) == Some{x} : Maybe<&2, U32>}, {U32.is_ne(x, 0) == True{} : Bool}))

def No(+e: Sh.Exp, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers) -> Data:
  Hp.Ex(U32, x => Gc.And({V.Num(e, n, vs, bs) == Some{x} : Maybe<&2, U32>}, {U32.is_ne(x, 0) == False{} : Bool}))

# a question whose answer is known
def part.yes(+t: Sh.Exp, +a: Sh.Code, +e: Sh.Code, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, h: Yes(t, n, vs, bs)) -> {T.Code(Sh.Code.if{t, a, e, Ma.End()}, n, vs, bs) == T.Code(a, n, vs, bs) : Maybe<&2, Me.St>}:
  match h:
    case (+x, (v, b)):
      Eg.if.part(True{}, Mx.X(t), G.Group.slice(a), G.Group.slice(e), n, vs, bs, x, v, b)

def part.no(+t: Sh.Exp, +a: Sh.Code, +e: Sh.Code, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, h: No(t, n, vs, bs)) -> {T.Code(Sh.Code.if{t, a, e, Ma.End()}, n, vs, bs) == T.Code(e, n, vs, bs) : Maybe<&2, Me.St>}:
  match h:
    case (+x, (v, b)):
      Eg.if.part(False{}, Mx.X(t), G.Group.slice(a), G.Group.slice(e), n, vs, bs, x, v, b)

# LEMMA want: the first lane gets ready
def want(+n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, g: Yes(G.V(G.Goes()), n, vs, bs), d: No(G.Due(), n, vs, bs), s: Yes(G.Soon(), n, vs, bs), b: Yes(G.Bare(), n, vs, bs)) -> {T.Code(Due.code(), n, vs, bs) == T.Code(G.Pieces.want(G.V(G.KF())), n, vs, bs) : Maybe<&2, Me.St>}:
  +end = {T.Code(G.Pieces.want(G.V(G.KF())), n, vs, bs) : Maybe<&2, Me.St>}
  Equal.trans(Maybe<&2, Me.St>, T.Code(Due.code(), n, vs, bs), T.Code(Known.code(), n, vs, bs), end, part.yes(G.V(G.Goes()), Known.code(), Ma.End(), n, vs, bs, g),
    Equal.trans(Maybe<&2, Me.St>, T.Code(Known.code(), n, vs, bs), T.Code(Soon.code(), n, vs, bs), end, part.no(G.Due(), G.Halt(G.V(G.KF())), Soon.code(), n, vs, bs, d),
      Equal.trans(Maybe<&2, Me.St>, T.Code(Soon.code(), n, vs, bs), T.Code(Offer.code(), n, vs, bs), end, part.yes(G.Soon(), Offer.code(), Ma.End(), n, vs, bs, s), part.yes(G.Bare(), G.Pieces.want(G.V(G.KF())), Show.code(), n, vs, bs, b))))

# LEMMA then: d is what comes behind it
def then(+d: Sh.Code, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, g: Yes(G.V(G.Goes()), n, vs, bs), e: No(G.Due(), n, vs, bs), s: Yes(G.Soon(), n, vs, bs), b: Yes(G.Bare(), n, vs, bs)) -> {T.Code(T.Then(Due.code(), d), n, vs, bs) == T.Goes(T.Code(G.Pieces.want(G.V(G.KF())), n, vs, bs), d, n) : Maybe<&2, Me.St>}:
  %want(n, vs, bs, g, e, s, b) : {T.Code(T.Then(Due.code(), d), n, vs, bs) == T.Goes(_, d, n) : Maybe<&2, Me.St>}
  T.then(Due.code(), d, n, vs, bs, {==})
