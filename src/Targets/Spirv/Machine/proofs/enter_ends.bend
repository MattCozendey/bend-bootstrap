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
import ./board_text.bend as Bt
import ./still.bend as St
import ./takes_text.bend as X
import ./work_start_text.bend as W
import ./work_start.bend as Ws
import ./work_over_text.bend as O
import ./work_over.bend as Ov
import ./decides_text.bend as D

# A lane that took an offer goes on to its turns
# ==============================================
#
# Behind Enter, Work.start asks whether the lane left, whether its new work counts, and whether the first lane goes back to its place. After Enter all three say no: so Run is 1 and nothing else changes.

# what the lane knows then. me: the lane. sd: where the first lane has its parked place, or 0
def Facts(+s: U32, +b: Bool, +me: U32, +sd: U32, +wish: U32) -> V.Facts():
  Con{V.Fact{G.Me(), A.Num{me}}, O.Facts(s, b, sd, 0, wish)}

def Runs(+vs: List<&2, U32>) -> List<&2, U32>:
  Me.With(U32, vs, Ma.Run(), 0, 1)

def Does() -> Sh.Exp:
  Ma.Eq(G.M(G.K(17)), G.K(1))

def there(b: Bool, +s: U32, +links: Nat, +rec: Nat, +sd: U32, +wish: U32) -> {V.Sx(Ov.There(), Nil{}, O.Facts(s, b, sd, 0, wish), O.Words(b, 0, 1), O.Areas(links, rec)) == Some{A.Num{0}} : Maybe<&2, A.Val>}:
  Ov.there(b, s, links, rec, 0, sd, 0, wish)

# all that is read is there
def Sure(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +rec: Nat, +s: U32, +b: Bool, +sd: U32, +wish: U32) -> Data:
  R.Sure(Nil{}, vs, O.Facts(s, b, sd, 0, wish), O.Words(b, 0, 1), bs, O.Areas(links, rec), s)

def over(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +rec: Nat, +s: U32, +n: U32, +b: Bool, +sd: U32, +wish: U32, +fi: A.Areas.fine(O.Areas(links, rec)), +r: L.Room(vs), +su: Sure(vs, bs, links, rec, s, b, sd, wish)) -> {T.Code(O.Over(), n, vs, bs) == Some{Me.St{vs, bs}} : Maybe<&2, Me.St>}:
  +fs = O.Facts(s, b, sd, 0, wish)
  +ps = O.Words(b, 0, 1)
  +rs = O.Areas(links, rec)
  Equal.trans(Maybe<&2, Me.St>, T.Code(O.Over(), n, vs, bs), T.Code(G.When(Ov.There(), Ov.Gone()), n, vs, bs), Some{Me.St{vs, bs}},
    Ws.when(Does(), G.When(Ov.There(), Ov.Gone()), n, vs, bs, 1, True{}, R.value(Does(), n, Nil{}, vs, fs, ps, bs, rs, s, A.Num{1}, r, fi, su, {==}), {==}),
    Ws.when(Ov.There(), Ov.Gone(), n, vs, bs, 0, False{}, R.value(Ov.There(), n, Nil{}, vs, fs, ps, bs, rs, s, A.Num{0}, r, fi, su, there(b, s, links, rec, sd, wish)), {==}))

def Look() -> Sh.Code:
  G.When(O.Test(), G.Park.look())

def look(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +rec: Nat, +s: U32, +n: U32, +b: Bool, +sd: U32, +wish: U32, +fi: A.Areas.fine(O.Areas(links, rec)), +r: L.Room(vs), +no: {O.Look(sd, 0, 1, wish) == 0 : U32},
    +su: R.Sure([V.Fact{Ma.Run(), A.Num{1}}], vs, O.Facts(s, b, sd, 0, wish), O.Words(b, 0, 1), bs, O.Areas(links, rec), s)) -> {T.Code(Look(), n, Runs(vs), bs) == Some{Me.St{Runs(vs), bs}} : Maybe<&2, Me.St>}:
  +fs = O.Facts(s, b, sd, 0, wish)
  +ps = O.Words(b, 0, 1)
  +rs = O.Areas(links, rec)
  Ws.when(O.Test(), G.Park.look(), n, Runs(vs), bs, O.Look(sd, 0, 1, wish), False{}, R.value(O.Test(), n, [V.Fact{Ma.Run(), A.Num{1}}], vs, fs, ps, bs, rs, s, A.Num{O.Look(sd, 0, 1, wish)}, r, fi, su, {==}),
    (%Equal.sym(U32, O.Look(sd, 0, 1, wish), 0, no) : {U32.is_ne(_, 0) == False{} : Bool}; {==}))

def part(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +rec: Nat, +s: U32, +n: U32, +b: Bool, +sd: U32, +wish: U32, +fi: A.Areas.fine(O.Areas(links, rec)), +r: L.Room(vs), +no: {O.Look(sd, 0, 1, wish) == 0 : U32}, +ha: L.Has.all(V.Un(O.Facts(s, b, sd, 0, wish), O.Areas(links, rec)), vs),
    +al: V.All(O.Words(b, 0, 1), O.Areas(links, rec), s, bs)) -> {T.Code(W.Part(), n, vs, bs) == Some{Me.St{Runs(vs), bs}} : Maybe<&2, Me.St>}:
  +fs = O.Facts(s, b, sd, 0, wish)
  +ps = O.Words(b, 0, 1)
  +rs = O.Areas(links, rec)
  +hb = V.known(fs, vs, G.Base(), A.Num{s}, rs, ha, {==})
  +su = {(ha, ({==}, (hb, al))) : Sure(vs, bs, links, rec, s, b, sd, wish)}
  +d = Ma.Let(Ma.Run(), Does(), Look())
  Equal.trans(Maybe<&2, Me.St>, T.Code(W.Part(), n, vs, bs), T.Code(d, n, vs, bs), Some{Me.St{Runs(vs), bs}},
    Equal.cong(Maybe<&2, Me.St>, Maybe<&2, Me.St>, m => T.Goes(m, d, n), T.Code(O.Over(), n, vs, bs), Some{Me.St{vs, bs}}, over(vs, bs, links, rec, s, n, b, sd, wish, fi, r, su)),
    Equal.trans(Maybe<&2, Me.St>, T.Code(d, n, vs, bs), T.Code(Look(), n, Runs(vs), bs), Some{Me.St{Runs(vs), bs}},
      St.set.by(Ma.Run(), Does(), Look(), n, Nil{}, vs, bs, rs, A.Num{1}, R.value(Does(), n, Nil{}, vs, fs, ps, bs, rs, s, A.Num{1}, r, fi, su, {==})),
      look(vs, bs, links, rec, s, n, b, sd, wish, fi, r, no, (ha, ({==}, (hb, al))))))

# STATEMENT. us, ds: where Enter begins. ws, cs: where it ends. links: the links of the slice at s. rec: the record that it took. The lane is one that works for offers, and the first lane has no wish or no parked place
def Entered() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+us: List<&2, U32> -> @+ds: Mm.Buffers -> @+ws: List<&2, U32> -> @+cs: Mm.Buffers -> @+links: Nat -> @+rec: Nat -> @+s: U32 -> @+n: U32 -> @+b: Bool -> @+me: U32 -> @+sd: U32 -> @+wish: U32 ->
    {T.Code(X.First(), n, vs, bs) == T.Code(G.Enter(), n, us, ds) : Maybe<&2, Me.St>} -> {T.Code(G.Enter(), n, us, ds) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>} ->
      {W.Is.lent(me, sd) == True{} : Bool} -> {O.Look(sd, 0, 1, wish) == 0 : U32} -> A.Areas.fine(O.Areas(links, rec)) -> A.Areas.fine(W.Areas(links)) -> L.Room(ws) -> L.Has.all(V.Un(Facts(s, b, me, sd, wish), O.Areas(links, rec)), ws) -> V.All(O.Words(b, 0, 1), O.Areas(links, rec), s, cs) ->
        {T.Code(D.Rest(), n, vs, bs) == T.Code(D.Last(), n, Runs(ws), cs) : Maybe<&2, Me.St>}

def few.facts(+ws: List<&2, U32>, +s: U32, +b: Bool, +me: U32, +sd: U32, +wish: U32, +links: Nat, +rec: Nat, h: L.Has.all(V.Un(Facts(s, b, me, sd, wish), O.Areas(links, rec)), ws)) -> L.Has.all(V.Un(W.Facts(s, me, sd), W.Areas(links)), ws):
  (hm, (hr, (hb, (_, (ha, _))))) = h
  (hr, (hb, (hm, (ha, Unit{}))))

def few.words(+cs: Mm.Buffers, +s: U32, +b: Bool, +links: Nat, +rec: Nat, h: V.All(O.Words(b, 0, 1), O.Areas(links, rec), s, cs)) -> V.All([V.Cell{1n, 17, A.Num{1}}], W.Areas(links), s, cs):
  (a, _) = h
  (a, Unit{})

def rest.facts(+ws: List<&2, U32>, +s: U32, +b: Bool, +me: U32, +sd: U32, +wish: U32, +links: Nat, +rec: Nat, h: L.Has.all(V.Un(Facts(s, b, me, sd, wish), O.Areas(links, rec)), ws)) -> L.Has.all(V.Un(O.Facts(s, b, sd, 0, wish), O.Areas(links, rec)), ws):
  (_, a) = h
  a

def entered() -> Entered():
  +vs => +bs => +us => +ds => +ws => +cs => +links => +rec => +s => +n => +b => +me => +sd => +wish => +h1 => +h2 => +hz => +no => +fi => +fw => +r => +ha => +al =>
    +one = Ws.enters()(vs, bs, us, ds, ws, cs, n, h1, h2)
    +two = Ws.stays.of(ws, cs, links, s, n, me, sd, 1, hz, {==}, fw, r, few.facts(ws, s, b, me, sd, wish, links, rec, ha), few.words(cs, s, b, links, rec, al))
    +three = part(ws, cs, links, rec, s, n, b, sd, wish, fi, r, no, rest.facts(ws, s, b, me, sd, wish, links, rec, ha), al)
    +start = {Equal.trans(Maybe<&2, Me.St>, T.Code(G.Work.start(), n, vs, bs), T.Code(W.Second(), n, ws, cs), Some{Me.St{Runs(ws), cs}}, one,
      Equal.trans(Maybe<&2, Me.St>, T.Code(W.Second(), n, ws, cs), T.Code(W.Part(), n, ws, cs), Some{Me.St{Runs(ws), cs}}, two, three)) : {T.Code(G.Work.start(), n, vs, bs) == Some{Me.St{Runs(ws), cs}} : Maybe<&2, Me.St>}}
    Equal.cong(Maybe<&2, Me.St>, Maybe<&2, Me.St>, m => T.Goes(m, D.Last(), n), T.Code(G.Work.start(), n, vs, bs), Some{Me.St{Runs(ws), cs}}, start)
