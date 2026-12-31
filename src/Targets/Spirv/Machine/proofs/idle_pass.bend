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
import ./decides.bend as Dd
import ./decide_text.bend as D
import ./takes_text.bend as X
import ../../../../Shared/proofs/half.bend as H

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

# The whole pass
# --------------
#
# Group.decide for such a lane: it has no entries (Fc is 0), so it looks at no record. ws: the variables after the first part of Work.start (../proofs/takes_text.bend), in which it gives nothing and takes nothing.

# b: the bank. pc: the pages of a piece. en: the number of the entries. rd, lt: the bits of the results
def Decides(+s: U32, +me: U32, +b: Bool, +pc: U32, +en: U32, +rd: U32, +lt: U32) -> V.Facts():
  Con{V.Fact{G.Ent(), A.Num{en}}, Con{V.Fact{G.Me(), A.Num{me}}, Con{V.Fact{G.Piece(), A.Num{pc}}, D.Facts(s, b, 0, rd, lt)}}}

# the variables when Work.start begins. f: the free lanes, as the first lane said. p: the word of the pieces
def Decided(+vs: List<&2, U32>, +me: U32, +pc: U32, +en: U32, +rd: U32, +f: U32, +p: U32) -> List<&2, U32>:
  L.Puts([L.Known{G.Lo(), Dt.Low(p, me, pc)}, L.Known{G.Ready(), rd}, L.Known{G.Aged(), en}, L.Known{G.Allowed(), f}, L.Known{G.Stage(), 0}], vs)

# STATEMENT. r0 to p7: the words of the entries
def Passes() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+ws: List<&2, U32> -> @+links: Nat -> @+s: U32 -> @+n: U32 -> @+me: U32 -> @+sa: U32 -> @+b: Bool -> @+pc: U32 -> @+en: U32 -> @+rd: U32 -> @+lt: U32 -> @+f: U32 -> @+p: U32 ->
    @+r0: U32 -> @+p0: U32 -> @+r1: U32 -> @+p1: U32 -> @+r2: U32 -> @+p2: U32 -> @+r3: U32 -> @+p3: U32 -> @+r4: U32 -> @+p4: U32 -> @+r5: U32 -> @+p5: U32 -> @+r6: U32 -> @+p6: U32 -> @+r7: U32 -> @+p7: U32 ->
    {U32.is_ne(me, 0) == True{} : Bool} -> {Me.Read(bs, 0, Dt.Said(links, G.At.pieces(), b)) == Some{p} : Maybe<&2, U32>} -> {Me.Read(bs, 0, Dt.Said(links, G.At.free.said(), b)) == Some{f} : Maybe<&2, U32>} -> A.Areas.fine(W.Areas(links)) -> L.Room(vs) ->
      L.Has.all(V.Un(Decides(s, me, b, pc, en, rd, lt), W.Areas(links)), vs) -> V.All(D.Words(r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7), W.Areas(links), s, bs) -> V.All(Words(sa), W.Areas(links), s, bs) ->
        {T.Code(X.First(), n, Decided(vs, me, pc, en, rd, f, p), bs) == Some{Me.St{ws, bs}} : Maybe<&2, Me.St>} -> L.Room(ws) -> L.Has.all(V.Un(Facts(s, me), W.Areas(links)), ws) ->
          {T.Code(G.Group.decide(), n, vs, bs) == Some{Me.St{Me.With(U32, ws, Ma.Run(), 0, 0), bs}} : Maybe<&2, Me.St>}

def lent(+me: U32, h: {U32.is_ne(me, 0) == True{} : Bool}) -> {W.Is.lent(me, 0) == True{} : Bool}:
  %Equal.sym(U32, U32.or(me, 0), me, H.u32.or.zero(me)) : {U32.is_ne(_, 0) == True{} : Bool}
  h

def rest(+vs: List<&2, U32>, +bs: Mm.Buffers, +ws: List<&2, U32>, +links: Nat, +s: U32, +n: U32, +me: U32, +sa: U32, +hm: {U32.is_ne(me, 0) == True{} : Bool}, +fi: A.Areas.fine(W.Areas(links)), +aw: V.All(Words(sa), W.Areas(links), s, bs), +e: {T.Code(X.First(), n, vs, bs) == Some{Me.St{ws, bs}} : Maybe<&2, Me.St>},
    +rw: L.Room(ws), +hw: L.Has.all(V.Un(Facts(s, me), W.Areas(links)), ws)) -> {T.Code(Dt.Rest(), n, vs, bs) == Some{Me.St{Me.With(U32, ws, Ma.Run(), 0, 0), bs}} : Maybe<&2, Me.St>}:
  Equal.trans(Maybe<&2, Me.St>, T.Goes(T.Code(G.Work.start(), n, vs, bs), Dt.Last(), n), T.Goes(T.Code(W.Second(), n, ws, bs), Dt.Last(), n), Some{Me.St{Me.With(U32, ws, Ma.Run(), 0, 0), bs}},
    Equal.cong(Maybe<&2, Me.St>, Maybe<&2, Me.St>, m => T.Goes(m, Dt.Last(), n), T.Code(G.Work.start(), n, vs, bs), T.Code(W.Second(), n, ws, bs), Ws.goes()(vs)(bs)(ws)(bs)(n)(e)),
    stops.of(ws, bs, links, s, n, me, sa, lent(me, hm), fi, rw, hw, aw))

def passes() -> Passes():
  +vs => +bs => +ws => +links => +s => +n => +me => +sa => +b => +pc => +en => +rd => +lt => +f => +p => +r0 => +p0 => +r1 => +p1 => +r2 => +p2 => +r3 => +p3 => +r4 => +p4 => +r5 => +p5 => +r6 => +p6 => +r7 => +p7 => +hm => +hp => +hf => +fi => +r => +ha => +al => +aw => +e => +rw => +hw =>
    Equal.trans(Maybe<&2, Me.St>, T.Code(G.Group.decide(), n, vs, bs), T.Code(Dt.Rest(), n, Decided(vs, me, pc, en, rd, f, p), bs), Some{Me.St{Me.With(U32, ws, Ma.Run(), 0, 0), bs}},
      Dd.helper()(vs)(bs)(links)(s)(n)(b)(0)(rd)(lt)(r0)(p0)(r1)(p1)(r2)(p2)(r3)(p3)(r4)(p4)(r5)(p5)(r6)(p6)(r7)(p7)(0)(0)(0)(0)(0)(0)(0)(0)(en)(me)(pc)(f)(p)(hm)(hp)(Inl{{==}})(Inl{{==}})(Inl{{==}})(Inl{{==}})(Inl{{==}})(Inl{{==}})(Inl{{==}})(Inl{{==}})(hf)(fi)(r)(ha)(al),
      rest(Decided(vs, me, pc, en, rd, f, p), bs, ws, links, s, n, me, sa, hm, fi, aw, e, rw, hw))
