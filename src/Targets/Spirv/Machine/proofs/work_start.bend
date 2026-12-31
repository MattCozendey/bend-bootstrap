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
import ./areas_then.bend as T
import ./board_text.bend as Bt
import ./takes_text.bend as X
import ./leave_end_text.bend as Y
import ./still.bend as St
import ./leave_end.bend as Le
import ./work_start_text.bend as W

# The start of the work, part by part
# ===================================

def parts() -> {G.Work.start() == G.Seq(X.First(), W.Second()) : Sh.Code}:
  {==}

def goes.of(+vs: List<&2, U32>, +bs: Mm.Buffers, +ws: List<&2, U32>, +cs: Mm.Buffers, +n: U32, +h: {T.Code(X.First(), n, vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}) -> {T.Code(G.Work.start(), n, vs, bs) == T.Code(W.Second(), n, ws, cs) : Maybe<&2, Me.St>}:
  %Equal.sym(Sh.Code, G.Work.start(), G.Seq(X.First(), W.Second()), parts()) : {T.Code(_, n, vs, bs) == T.Code(W.Second(), n, ws, cs) : Maybe<&2, Me.St>}
  Equal.cong(Maybe<&2, Me.St>, Maybe<&2, Me.St>, m => T.Goes(m, W.Second(), n), T.Code(X.First(), n, vs, bs), Some{Me.St{ws, cs}}, h)

def goes() -> W.Goes():
  +vs => +bs => +ws => +cs => +n => +h => goes.of(vs, bs, ws, cs, n, h)

def enters() -> W.Enters():
  +vs => +bs => +us => +ds => +ws => +cs => +n => +a => +h => goes.of(vs, bs, ws, cs, n, Equal.trans(Maybe<&2, Me.St>, T.Code(X.First(), n, vs, bs), T.Code(G.Enter(), n, us, ds), Some{Me.St{ws, cs}}, a, h))

# a question on a state that nothing changed yet
def when(+t: Sh.Exp, +a: Sh.Code, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +x: U32, +q: Bool, +ht: {V.Num(t, n, vs, bs) == Some{x} : Maybe<&2, U32>}, +hq: {U32.is_ne(x, 0) == q : Bool}) -> {T.Code(G.When(t, a), n, vs, bs) == T.Code(Bool.pick(Sh.Code, q, a, Ma.End()), n, vs, bs) : Maybe<&2, Me.St>}:
  Le.ask.by(t, a, n, Nil{}, vs, bs, Nil{}, x, q, ht, hq)

def Rest(c: Sh.Code) -> Sh.Code:
  match c:
    case Sh.Code.if{_, a, _, _}:
      a
    case d:
      d

def Board29() -> Sh.Exp:
  Ma.And(G.Board(G.V(G.Me()), G.K(0)), G.K(29))

def first.is() -> {X.First() == G.When(Board29(), Rest(X.First())) : Sh.Code}:
  {==}

def skips.of(+vs: List<&2, U32>, +bs: Mm.Buffers, +n: U32, +w: U32, +hw: {V.Num(G.Board(G.V(G.Me()), G.K(0)), n, vs, bs) == Some{w} : Maybe<&2, U32>}, +e: {U32.and(w, 29) == 0 : U32}) -> {T.Code(X.First(), n, vs, bs) == Some{Me.St{vs, bs}} : Maybe<&2, Me.St>}:
  %Equal.sym(Sh.Code, X.First(), G.When(Board29(), Rest(X.First())), first.is()) : {T.Code(_, n, vs, bs) == Some{Me.St{vs, bs}} : Maybe<&2, Me.St>}
  when(Board29(), Rest(X.First()), n, vs, bs, U32.and(w, 29), False{}, St.two(Sh.Bin.and{}, G.Board(G.V(G.Me()), G.K(0)), G.K(29), n, vs, bs, w, 29, hw, {==}), (%Equal.sym(U32, U32.and(w, 29), 0, e) : {U32.is_ne(_, 0) == False{} : Bool}; {==}))

def skips() -> W.Skips():
  +vs => +bs => +n => +w => +hw => +e => goes.of(vs, bs, vs, bs, n, skips.of(vs, bs, n, w, hw, e))

def lent(+z: Bool, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +me: U32, +sd: U32, +hm: Bt.Vars.has(vs, G.Me(), me), +hs: Bt.Vars.has(vs, G.Aside(), sd), +hz: {W.Is.lent(me, sd) == z : Bool}) -> {T.Code(W.Second(), n, vs, bs) == T.Code(Bool.pick(Sh.Code, z, W.Lends(), Ma.End()), n, vs, bs) : Maybe<&2, Me.St>}:
  when(G.Lent(), W.Lends(), n, vs, bs, U32.or(me, sd), z, St.two(Sh.Bin.or{}, G.V(G.Me()), G.V(G.Aside()), n, vs, bs, me, sd, hm, hs), hz)

def owner() -> W.Owner():
  +vs => +bs => +links => +s => +n => +me => +sd => +d => +hz => +fi => +r => +ha => +al => lent(False{}, n, vs, bs, me, sd, V.known(W.Facts(s, me, sd), vs, G.Me(), A.Num{me}, W.Areas(links), ha, {==}), V.known(W.Facts(s, me, sd), vs, G.Aside(), A.Num{sd}, W.Areas(links), ha, {==}), hz)

def stays.of(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +s: U32, +n: U32, +me: U32, +sd: U32, +d: U32, +hz: {W.Is.lent(me, sd) == True{} : Bool}, +hd: {U32.is_eq(d, 4) == False{} : Bool}, +fi: A.Areas.fine(W.Areas(links)), +r: L.Room(vs), +ha: L.Has.all(V.Un(W.Facts(s, me, sd), W.Areas(links)), vs), +al: V.All([V.Cell{1n, 17, A.Num{d}}], W.Areas(links), s, bs)) -> {T.Code(W.Second(), n, vs, bs) == T.Code(W.Part(), n, vs, bs) : Maybe<&2, Me.St>}:
  Equal.trans(Maybe<&2, Me.St>, T.Code(W.Second(), n, vs, bs), T.Code(W.Lends(), n, vs, bs), T.Code(W.Part(), n, vs, bs), lent(True{}, n, vs, bs, me, sd, V.known(W.Facts(s, me, sd), vs, G.Me(), A.Num{me}, W.Areas(links), ha, {==}), V.known(W.Facts(s, me, sd), vs, G.Aside(), A.Num{sd}, W.Areas(links), ha, {==}), hz),
    Equal.cong(Maybe<&2, Me.St>, Maybe<&2, Me.St>, m => T.Goes(m, W.Part(), n), T.Code(G.When(Ma.Eq(G.M(G.K(17)), G.K(4)), G.Leave.end()), n, vs, bs), Some{Me.St{vs, bs}},
      when(Ma.Eq(G.M(G.K(17)), G.K(4)), G.Leave.end(), n, vs, bs, Me.Bit(U32.is_eq(d, 4)), False{}, R.value(Ma.Eq(G.M(G.K(17)), G.K(4)), n, Nil{}, vs, W.Facts(s, me, sd), [V.Cell{1n, 17, A.Num{d}}], bs, W.Areas(links), s, A.Num{Me.Bit(U32.is_eq(d, 4))}, r, fi, (ha, ({==}, (V.known(W.Facts(s, me, sd), vs, G.Base(), A.Num{s}, W.Areas(links), ha, {==}), al))), {==}),
        Equal.trans(Bool, U32.is_ne(Me.Bit(U32.is_eq(d, 4)), 0), U32.is_eq(d, 4), False{}, T.bit(U32.is_eq(d, 4)), hd))))

def stays() -> W.Stays():
  +vs => +bs => +links => +s => +n => +me => +sd => +d => +hz => +hd => +fi => +r => +ha => +al => stays.of(vs, bs, links, s, n, me, sd, d, hz, hd, fi, r, ha, al)

def left.up(+vs: List<&2, U32>, +bs: Mm.Buffers, +l: U32, +me: U32, +sd: U32, +hm: Bt.Vars.has(vs, G.Me(), me), +hs: Bt.Vars.has(vs, G.Aside(), sd), +hz: {W.Is.lent(me, sd) == True{} : Bool}, +h4: {V.Num(Ma.Eq(G.M(G.K(17)), G.K(4)), l, vs, bs) == Some{1} : Maybe<&2, U32>}) -> {T.Code(W.Second(), l, vs, bs) == T.Code(T.Then(G.Leave.end(), W.Part()), l, vs, bs) : Maybe<&2, Me.St>}:
  Equal.trans(Maybe<&2, Me.St>, T.Code(W.Second(), l, vs, bs), T.Code(W.Lends(), l, vs, bs), T.Code(T.Then(G.Leave.end(), W.Part()), l, vs, bs), lent(True{}, l, vs, bs, me, sd, hm, hs, hz),
    Equal.trans(Maybe<&2, Me.St>, T.Code(W.Lends(), l, vs, bs), T.Goes(T.Code(G.Leave.end(), l, vs, bs), W.Part(), l), T.Code(T.Then(G.Leave.end(), W.Part()), l, vs, bs),
      Equal.cong(Maybe<&2, Me.St>, Maybe<&2, Me.St>, m => T.Goes(m, W.Part(), l), T.Code(G.When(Ma.Eq(G.M(G.K(17)), G.K(4)), G.Leave.end()), l, vs, bs), T.Code(G.Leave.end(), l, vs, bs), when(Ma.Eq(G.M(G.K(17)), G.K(4)), G.Leave.end(), l, vs, bs, 1, True{}, h4, {==})),
      Equal.sym(Maybe<&2, Me.St>, T.Code(T.Then(G.Leave.end(), W.Part()), l, vs, bs), T.Goes(T.Code(G.Leave.end(), l, vs, bs), W.Part(), l), T.then(G.Leave.end(), W.Part(), l, vs, bs, {==}))))

def lefts.of(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +o: Nat, +s: U32, +l: U32, +n: Nat, +b: Bool, +h: Y.Heard, +me: U32, +sd: U32, +w: U32, +lf: Bool, +y: U32, +t: U32, +v: U32, +j: U32, +hz: {W.Is.lent(me, sd) == True{} : Bool}, +hs: Bt.Vars.has(vs, G.Aside(), sd), +h1: L.Yes(Nat.is_le(1n, n)), +h8: L.Yes(Nat.is_le(n, 8n)), +hw: {V.Num(Y.Lanes(), l, vs, bs) == Some{w} : Maybe<&2, U32>}, +fi: A.Areas.fine(Y.Areas(links, o)), +r: L.Room(vs), +ha: L.Has.all(V.Un(Y.Facts(s, b, n, me), Y.Areas(links, o)), vs), +al: V.All(Y.Words(n, b, 4, Y.Heard.word(h), y, Me.Bit(lf), t), Y.Areas(links, o), s, bs), +mi: R.Miss(Y.Words(n, b, 4, Y.Heard.word(h), y, Me.Bit(lf), t), Y.Areas(links, o), s, v, j)) ->
    T.Until(T.Code(W.Second(), l, vs, bs), W.Part(), Y.After(n, b, h, me, w, lf, 4, y, t), l, vs, Y.Facts(s, b, n, me), bs, Y.Areas(links, o), s, v, j):
  T.until.from(T.Code(W.Second(), l, vs, bs), T.Code(T.Then(G.Leave.end(), W.Part()), l, vs, bs), W.Part(), Y.After(n, b, h, me, w, lf, 4, y, t), l, vs, Y.Facts(s, b, n, me), bs, bs, Y.Areas(links, o), s, v, j,
    left.up(vs, bs, l, me, sd, V.known(Y.Facts(s, b, n, me), vs, G.Me(), A.Num{me}, Y.Areas(links, o), ha, {==}), hs, hz, R.value(Ma.Eq(G.M(G.K(17)), G.K(4)), l, Nil{}, vs, Y.Facts(s, b, n, me), Y.Words(n, b, 4, Y.Heard.word(h), y, Me.Bit(lf), t), bs, Y.Areas(links, o), s, A.Num{1}, r, fi, (ha, ({==}, (V.known(Y.Facts(s, b, n, me), vs, G.Base(), A.Num{s}, Y.Areas(links, o), ha, {==}), al))), {==})), ({==}, {==}),
    T.until(G.Leave.end(), W.Part(), Y.After(n, b, h, me, w, lf, 4, y, t), l, Nil{}, vs, Y.Facts(s, b, n, me), bs, Y.Areas(links, o), s, v, j, {==}, Le.leaves()(vs)(bs)(links)(o)(s)(l)(n)(b)(h)(me)(w)(lf)(4)(y)(t)(v)(j)(h1)(h8)(hw)(fi)(r)(ha)(al)(mi)))

def lefts() -> W.Lefts():
  +vs => +bs => +links => +o => +s => +l => +n => +b => +h => +me => +sd => +w => +lf => +y => +t => +v => +j => +hz => +hs => +h1 => +h8 => +hw => +fi => +r => +ha => +al => +mi => lefts.of(vs, bs, links, o, s, l, n, b, h, me, sd, w, lf, y, t, v, j, hz, hs, h1, h8, hw, fi, r, ha, al, mi)
