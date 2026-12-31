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
import ./still.bend as St
import ./leave_end.bend as Le
import ./work_start_text.bend as W
import ./work_start.bend as Ws
import ./decides_text.bend as Dt

# A lane without work stops
# =========================
#
# Work.start of ../group.bend from its second part on, and the end of Group.decide, for a lane from 1 on whose word 17 is 0: Run is 0 then, so its loop ends, and it writes nothing.

# s: where the slice starts. me: the lane
def Facts(+s: U32, +me: U32) -> V.Facts():
  [V.Fact{G.Rel(), A.Wrd{1n, 0}}, V.Fact{G.Base(), A.Num{s}}, V.Fact{G.Me(), A.Num{me}}, V.Fact{G.Aside(), A.Num{0}}, V.Fact{G.Stage(), A.Num{0}}, V.Fact{G.Fail(), A.Num{0}}, V.Fact{G.Wish(), A.Num{0}}]

# sa: where its nursery starts, or 0
def Words(+sa: U32) -> V.Cells():
  [V.Cell{1n, 17, A.Num{0}}, V.Cell{0n, G.Reg.start(), A.Num{sa}}]

# STATEMENT
def Stops() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+links: Nat -> @+s: U32 -> @+n: U32 -> @+me: U32 -> @+sa: U32 -> {W.Is.lent(me, 0) == True{} : Bool} -> A.Areas.fine(W.Areas(links)) -> L.Room(vs) -> L.Has.all(V.Un(Facts(s, me), W.Areas(links)), vs) -> V.All(Words(sa), W.Areas(links), s, bs) ->
    {T.Code(G.Seq(W.Second(), Dt.Last()), n, vs, bs) == Some{Me.St{Me.With(U32, vs, Ma.Run(), 0, 0), bs}} : Maybe<&2, Me.St>}

# Proof
# -----

def Fails() -> Sh.Code:
  G.When(G.Rec(G.M(G.K(G.At.own())), Ma.Add(G.K(9), G.V(G.Bank()))), G.Hold(G.K(17), G.K(5), Ma.Let(G.Fail(), G.K(1), Ma.End())))

def Goes.back() -> Sh.Exp:
  Ma.And(Ma.And(Ma.Ne(G.V(G.Aside()), G.K(0)), Ma.Eq(G.V(G.Fail()), G.K(0))), Ma.Join(Ma.Eq(G.V(Ma.Run()), G.K(0)), G.V(G.Wish())))

def Runs() -> Sh.Code:
  Ma.Let(Ma.Run(), Ma.Eq(G.M(G.K(17)), G.K(1)), G.When(Goes.back(), G.Park.look()))

def part.is() -> {W.Part() == G.Seq(G.When(Ma.Eq(G.M(G.K(17)), G.K(1)), Fails()), Runs()) : Sh.Code}:
  {==}

def Starts() -> Sh.Exp:
  Ma.And(Ma.Eq(G.V(G.Stage()), G.K(0)), Ma.And(G.V(Ma.Run()), Ma.Ne(G.Reg(G.Reg.start()), G.K(0))))

def Tops() -> Sh.Code:
  G.Seq(G.When(Ma.Eq(G.V(G.Me()), G.K(0)), Ma.Let(G.Flat(), Ma.Ne(Sh.Exp.at{2, G.K(0)}, G.K(0)), Ma.End())), G.Seq(G.Lates(), G.Top()))

def last.is() -> {Dt.Last() == G.When(Starts(), Tops()) : Sh.Code}:
  {==}

def Zero() -> V.Facts():
  [V.Fact{Ma.Run(), A.Num{0}}]

def none(q: Bool) -> {U32.is_ne(U32.and(1, U32.and(0, Me.Bit(q))), 0) == False{} : Bool}:
  match q:
    case True{}:
      {==}
    case False{}:
      {==}

# the state of the variables, before Run is set and after it
def sure(+us: V.Facts(), +vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +s: U32, +me: U32, +sa: U32, +ha: L.Has.all(V.Un(Facts(s, me), W.Areas(links)), vs), +al: V.All(Words(sa), W.Areas(links), s, bs), +g: L.Yes(L.Sets.ok(V.Un(us, W.Areas(links)))),
    +b: {L.Look(V.Un(us, W.Areas(links)), vs, G.Base()) == Me.At(U32, vs, G.Base(), 0) : Maybe<&2, U32>}) -> R.Sure(us, vs, Facts(s, me), Words(sa), bs, W.Areas(links), s):
  (ha, (g, (Equal.trans(Maybe<&2, U32>, L.Look(V.Un(us, W.Areas(links)), vs, G.Base()), Me.At(U32, vs, G.Base(), 0), Some{s}, b, V.known(Facts(s, me), vs, G.Base(), A.Num{s}, W.Areas(links), ha, {==})), al)))

# the end does nothing when Run is 0
def last(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +s: U32, +n: U32, +me: U32, +sa: U32, +fi: A.Areas.fine(W.Areas(links)), +r: L.Room(vs), +ha: L.Has.all(V.Un(Facts(s, me), W.Areas(links)), vs), +al: V.All(Words(sa), W.Areas(links), s, bs)) ->
    {T.Code(Dt.Last(), n, Me.With(U32, vs, Ma.Run(), 0, 0), bs) == Some{Me.St{Me.With(U32, vs, Ma.Run(), 0, 0), bs}} : Maybe<&2, Me.St>}:
  %Equal.sym(Sh.Code, Dt.Last(), G.When(Starts(), Tops()), last.is()) : {T.Code(_, n, Me.With(U32, vs, Ma.Run(), 0, 0), bs) == Some{Me.St{Me.With(U32, vs, Ma.Run(), 0, 0), bs}} : Maybe<&2, Me.St>}
  Le.ask.by(Starts(), Tops(), n, Zero(), vs, bs, W.Areas(links), U32.and(1, U32.and(0, Me.Bit(U32.is_ne(sa, 0)))), False{},
    R.value(Starts(), n, Zero(), vs, Facts(s, me), Words(sa), bs, W.Areas(links), s, A.Num{U32.and(1, U32.and(0, Me.Bit(U32.is_ne(sa, 0))))}, r, fi, sure(Zero(), vs, bs, links, s, me, sa, ha, al, {==}, {==}), {==}), none(U32.is_ne(sa, 0)))

def runs(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +s: U32, +n: U32, +me: U32, +sa: U32, +fi: A.Areas.fine(W.Areas(links)), +r: L.Room(vs), +ha: L.Has.all(V.Un(Facts(s, me), W.Areas(links)), vs), +al: V.All(Words(sa), W.Areas(links), s, bs)) ->
    {T.Code(Runs(), n, vs, bs) == Some{Me.St{Me.With(U32, vs, Ma.Run(), 0, 0), bs}} : Maybe<&2, Me.St>}:
  Equal.trans(Maybe<&2, Me.St>, T.Code(Runs(), n, vs, bs), R.Run(G.When(Goes.back(), G.Park.look()), n, Zero(), vs, bs, W.Areas(links)), Some{Me.St{Me.With(U32, vs, Ma.Run(), 0, 0), bs}},
    St.set(Ma.Run(), Ma.Eq(G.M(G.K(17)), G.K(1)), G.When(Goes.back(), G.Park.look()), n, Nil{}, vs, Facts(s, me), Words(sa), bs, W.Areas(links), s, A.Num{0}, r, fi, sure(Nil{}, vs, bs, links, s, me, sa, ha, al, {==}, {==}), {==}),
    Le.ask.by(Goes.back(), G.Park.look(), n, Zero(), vs, bs, W.Areas(links), 0, False{}, R.value(Goes.back(), n, Zero(), vs, Facts(s, me), Words(sa), bs, W.Areas(links), s, A.Num{0}, r, fi, sure(Zero(), vs, bs, links, s, me, sa, ha, al, {==}, {==}), {==}), {==}))

def part(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +s: U32, +n: U32, +me: U32, +sa: U32, +fi: A.Areas.fine(W.Areas(links)), +r: L.Room(vs), +ha: L.Has.all(V.Un(Facts(s, me), W.Areas(links)), vs), +al: V.All(Words(sa), W.Areas(links), s, bs)) ->
    {T.Code(W.Part(), n, vs, bs) == Some{Me.St{Me.With(U32, vs, Ma.Run(), 0, 0), bs}} : Maybe<&2, Me.St>}:
  %Equal.sym(Sh.Code, W.Part(), G.Seq(G.When(Ma.Eq(G.M(G.K(17)), G.K(1)), Fails()), Runs()), part.is()) : {T.Code(_, n, vs, bs) == Some{Me.St{Me.With(U32, vs, Ma.Run(), 0, 0), bs}} : Maybe<&2, Me.St>}
  Equal.trans(Maybe<&2, Me.St>, T.Goes(T.Code(G.When(Ma.Eq(G.M(G.K(17)), G.K(1)), Fails()), n, vs, bs), Runs(), n), T.Code(Runs(), n, vs, bs), Some{Me.St{Me.With(U32, vs, Ma.Run(), 0, 0), bs}},
    Equal.cong(Maybe<&2, Me.St>, Maybe<&2, Me.St>, m => T.Goes(m, Runs(), n), T.Code(G.When(Ma.Eq(G.M(G.K(17)), G.K(1)), Fails()), n, vs, bs), Some{Me.St{vs, bs}},
      Ws.when(Ma.Eq(G.M(G.K(17)), G.K(1)), Fails(), n, vs, bs, 0, False{}, R.value(Ma.Eq(G.M(G.K(17)), G.K(1)), n, Nil{}, vs, Facts(s, me), Words(sa), bs, W.Areas(links), s, A.Num{0}, r, fi, sure(Nil{}, vs, bs, links, s, me, sa, ha, al, {==}, {==}), {==}), {==})),
    runs(vs, bs, links, s, n, me, sa, fi, r, ha, al))

def lends(+vs: List<&2, U32>, +links: Nat, +s: U32, +me: U32, +ha: L.Has.all(V.Un(Facts(s, me), W.Areas(links)), vs)) -> L.Has.all(V.Un(W.Facts(s, me, 0), W.Areas(links)), vs):
  (V.known(Facts(s, me), vs, G.Rel(), A.Wrd{1n, 0}, W.Areas(links), ha, {==}), (V.known(Facts(s, me), vs, G.Base(), A.Num{s}, W.Areas(links), ha, {==}), (V.known(Facts(s, me), vs, G.Me(), A.Num{me}, W.Areas(links), ha, {==}), (V.known(Facts(s, me), vs, G.Aside(), A.Num{0}, W.Areas(links), ha, {==}), Unit{}))))

def stops.of(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +s: U32, +n: U32, +me: U32, +sa: U32, +hz: {W.Is.lent(me, 0) == True{} : Bool}, +fi: A.Areas.fine(W.Areas(links)), +r: L.Room(vs), +ha: L.Has.all(V.Un(Facts(s, me), W.Areas(links)), vs), +al: V.All(Words(sa), W.Areas(links), s, bs)) ->
    {T.Code(G.Seq(W.Second(), Dt.Last()), n, vs, bs) == Some{Me.St{Me.With(U32, vs, Ma.Run(), 0, 0), bs}} : Maybe<&2, Me.St>}:
  +ws = Me.With(U32, vs, Ma.Run(), 0, 0)
  Equal.trans(Maybe<&2, Me.St>, T.Goes(T.Code(W.Second(), n, vs, bs), Dt.Last(), n), T.Code(Dt.Last(), n, ws, bs), Some{Me.St{ws, bs}},
    Equal.cong(Maybe<&2, Me.St>, Maybe<&2, Me.St>, m => T.Goes(m, Dt.Last(), n), T.Code(W.Second(), n, vs, bs), Some{Me.St{ws, bs}},
      Equal.trans(Maybe<&2, Me.St>, T.Code(W.Second(), n, vs, bs), T.Code(W.Part(), n, vs, bs), Some{Me.St{ws, bs}},
        Ws.stays()(vs)(bs)(links)(s)(n)(me)(0)(0)(hz)({==})(fi)(r)(lends(vs, links, s, me, ha))((V.find(Words(sa), 1n, 17, A.Num{0}, W.Areas(links), s, bs, al, {==}), Unit{})), part(vs, bs, links, s, n, me, sa, fi, r, ha, al))),
    last(vs, bs, links, s, n, me, sa, fi, r, ha, al))

def stops() -> Stops():
  +vs => +bs => +links => +s => +n => +me => +sa => +hz => +fi => +r => +ha => +al => stops.of(vs, bs, links, s, n, me, sa, hz, fi, r, ha, al)
