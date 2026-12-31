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
import ./cells.bend as C
import ./leave_end.bend as Le
import ./leave_end_text.bend as Y
import ./ones.bend as On
import ./park_look_text.bend as Lk
import ./spares.bend as Sp
import ./work_away.bend as Aw
import ./work_over_text.bend as P
import ./work_start.bend as Ws
import ./work_start_text.bend as W
import ./work_whole.bend as Ww

# The first lane, away from its place, that left the work of an offer
# ===================================================================
#
# The second part of Work.start (W.Second), when the link 17 is 4: Leave.end sees whether there is a result, and then the lane goes on as in ./work_away.bend. With a result it is at work, without one it has none.
# n: its entries. h: what the record o of the last one says. The others as in ./leave_end_text.bend.

# The words that Leave.end leaves
# -------------------------------

def Links(+n: Nat) -> Data:
  K.P2({U32.is_eq(Ww.At(n), G.At.wait()) == False{} : Bool}, K.P2({U32.is_eq(Ww.At(n), G.At.idle()) == False{} : Bool}, K.P2({U32.is_eq(Ww.At(n), G.At.solo()) == False{} : Bool}, K.P2({U32.is_eq(Ww.At(n), G.At.park()) == False{} : Bool}, {U32.is_eq(Ww.At(n), G.At.own()) == False{} : Bool}))))

def links.no(n: Nat, h1: L.Yes(Nat.is_le(1n, n)), h8: L.Yes(Nat.is_le(n, 8n))) -> Links(n):
  match n h1 h8:
    case 0n h1 _:
      K.ff(Links(0n), h1)
    case 1n+(0n) _ _:
      ({==}, ({==}, ({==}, ({==}, {==}))))
    case 1n+(1n+(0n)) _ _:
      ({==}, ({==}, ({==}, ({==}, {==}))))
    case 1n+(1n+(1n+(0n))) _ _:
      ({==}, ({==}, ({==}, ({==}, {==}))))
    case 1n+(1n+(1n+(1n+(0n)))) _ _:
      ({==}, ({==}, ({==}, ({==}, {==}))))
    case 1n+(1n+(1n+(1n+(1n+(0n))))) _ _:
      ({==}, ({==}, ({==}, ({==}, {==}))))
    case 1n+(1n+(1n+(1n+(1n+(1n+(0n)))))) _ _:
      ({==}, ({==}, ({==}, ({==}, {==}))))
    case 1n+(1n+(1n+(1n+(1n+(1n+(1n+(0n))))))) _ _:
      ({==}, ({==}, ({==}, ({==}, {==}))))
    case 1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+(0n)))))))) _ _:
      ({==}, ({==}, ({==}, ({==}, {==}))))
    case 1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+(+m))))))))) _ h8:
      K.ff(Links(1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+(m)))))))))), h8)

# z: one more record. The word q of the area r is none of those that Leave.end knows
def Off(+links: Nat, +o: Nat, +z: Nat, +s: U32, +n: Nat, +b: Bool, +h: Y.Heard, +lf: Bool, +y: U32, +t: U32, +r: Nat, +q: U32) -> Data:
  R.Miss(Y.Words(n, b, 4, Y.Heard.word(h), y, Me.Bit(lf), t), Y.Areas(links, o), s, A.Buf(Ww.Rs4(links, o, z), r), A.Addr(Ww.Rs4(links, o, z), s, r, q))

def off.link(+links: Nat, +o: Nat, +z: Nat, +s: U32, +n: Nat, +b: Bool, +h: Y.Heard, +lf: Bool, +y: U32, +t: U32, +q: U32, +fi: A.Areas.fine(Ww.Rs4(links, o, z)), +hn: {A.Has(Ww.Rs4(links, o, z), 1n, Ww.At(n)) == True{} : Bool}, +hq: {A.Has(Ww.Rs4(links, o, z), 1n, q) == True{} : Bool}, +e17: {V.Same(1n, 17, 1n, q) == False{} : Bool}, +en: {U32.is_eq(Ww.At(n), q) == False{} : Bool}) -> Off(links, o, z, s, n, b, h, lf, y, t, 1n, q):
  +rs = Ww.Rs4(links, o, z)
  (R.apart(rs, s, 1n, 17, 1n, q, fi, {==}, hq, e17), (R.apart(rs, s, 1n, Ww.At(n), 1n, q, fi, hn, hq, en), (R.apart(rs, s, 2n, 2, 1n, q, fi, {==}, hq, {==}), (R.apart(rs, s, 2n, 3, 1n, q, fi, {==}, hq, {==}), (R.apart(rs, s, 2n, 6, 1n, q, fi, {==}, hq, {==}), (R.apart(rs, s, 2n, 7, 1n, q, fi, {==}, hq, {==}), Unit{}))))))

def off.record(+links: Nat, +o: Nat, +z: Nat, +s: U32, +n: Nat, +b: Bool, +h: Y.Heard, +lf: Bool, +y: U32, +t: U32, +q: U32, +fi: A.Areas.fine(Ww.Rs4(links, o, z)), +hn: {A.Has(Ww.Rs4(links, o, z), 1n, Ww.At(n)) == True{} : Bool}, +hq: {A.Has(Ww.Rs4(links, o, z), 3n, q) == True{} : Bool}) -> Off(links, o, z, s, n, b, h, lf, y, t, 3n, q):
  +rs = Ww.Rs4(links, o, z)
  (R.apart(rs, s, 1n, 17, 3n, q, fi, {==}, hq, {==}), (R.apart(rs, s, 1n, Ww.At(n), 3n, q, fi, hn, hq, {==}), (R.apart(rs, s, 2n, 2, 3n, q, fi, {==}, hq, {==}), (R.apart(rs, s, 2n, 3, 3n, q, fi, {==}, hq, {==}), (R.apart(rs, s, 2n, 6, 3n, q, fi, {==}, hq, {==}), (R.apart(rs, s, 2n, 7, 3n, q, fi, {==}, hq, {==}), Unit{}))))))

# The run of Leave.end
# --------------------

# all that Leave.end asks for
def Asks(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +o: Nat, +s: U32, +l: U32, +n: Nat, +b: Bool, +h: Y.Heard, +me: U32, +w: U32, +lf: Bool, +y: U32, +t: U32) -> Data:
  K.P2(K.P2(L.Yes(Nat.is_le(1n, n)), L.Yes(Nat.is_le(n, 8n))), K.P2({V.Num(Y.Lanes(), l, vs, bs) == Some{w} : Maybe<&2, U32>}, K.P2(L.Room(vs), K.P2(L.Has.all(V.Un(Y.Facts(s, b, n, me), Y.Areas(links, o)), vs), V.All(Y.Words(n, b, 4, Y.Heard.word(h), y, Me.Bit(lf), t), Y.Areas(links, o), s, bs)))))

def runs(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +o: Nat, +s: U32, +l: U32, +n: Nat, +b: Bool, +h: Y.Heard, +me: U32, +w: U32, +lf: Bool, +y: U32, +t: U32, +us: V.Facts(), +ps: V.Cells(), +i: U32, +j: U32, +e: {Y.After(n, b, h, me, w, lf, 4, y, t) == R.State{us, ps} : R.State}, +fi: A.Areas.fine(Y.Areas(links, o)), a: Asks(vs, bs, links, o, s, l, n, b, h, me, w, lf, y, t), +mi: R.Miss(Y.Words(n, b, 4, Y.Heard.word(h), y, Me.Bit(lf), t), Y.Areas(links, o), s, i, j)) ->
    R.Ends(T.Code(G.Leave.end(), l, vs, bs), R.State{us, ps}, vs, Y.Facts(s, b, n, me), bs, Y.Areas(links, o), s, i, j):
  match a:
    case Tuple{Tuple{+h1, +h8}, Tuple{+hw, Tuple{+r, Tuple{+ha, +al}}}}:
      %e : R.Ends(T.Code(G.Leave.end(), l, vs, bs), _, vs, Y.Facts(s, b, n, me), bs, Y.Areas(links, o), s, i, j)
      Le.leaves()(vs)(bs)(links)(o)(s)(l)(n)(b)(h)(me)(w)(lf)(4)(y)(t)(i)(j)(h1)(h8)(hw)(fi)(r)(ha)(al)(mi)

def Ran(+vs: List<&2, U32>, +bs: Mm.Buffers, +cs: Mm.Buffers, +links: Nat, +o: Nat, +l: U32, +us: V.Facts()) -> Data:
  {T.Code(G.Leave.end(), l, vs, bs) == Some{Me.St{L.Puts(V.Un(us, Y.Areas(links, o)), vs), cs}} : Maybe<&2, Me.St>}

def stays(+vs: List<&2, U32>, +bs: Mm.Buffers, +cs: Mm.Buffers, +links: Nat, +o: Nat, +s: U32, +l: U32, +n: Nat, +b: Bool, +h: Y.Heard, +me: U32, +w: U32, +lf: Bool, +y: U32, +t: U32, +us: V.Facts(), +ps: V.Cells(), +i: U32, +j: U32, +e: {Y.After(n, b, h, me, w, lf, 4, y, t) == R.State{us, ps} : R.State}, +fi: A.Areas.fine(Y.Areas(links, o)), +a: Asks(vs, bs, links, o, s, l, n, b, h, me, w, lf, y, t), +run: Ran(vs, bs, cs, links, o, l, us), +mi: R.Miss(Y.Words(n, b, 4, Y.Heard.word(h), y, Me.Bit(lf), t), Y.Areas(links, o), s, i, j)) -> C.Kept(bs, cs, i, j):
  On.stays.of(T.Code(G.Leave.end(), l, vs, bs), us, ps, vs, Y.Facts(s, b, n, me), bs, cs, Y.Areas(links, o), s, i, j, run, runs(vs, bs, links, o, s, l, n, b, h, me, w, lf, y, t, us, ps, i, j, e, fi, a, mi))

def has.entry(+links: Nat, +o: Nat, +z: Nat, +n: Nat, +b: Bool, +h: Y.Heard, +lf: Bool, +y: U32, +t: U32, +s: U32, +bs: Mm.Buffers, al: V.All(Y.Words(n, b, 4, Y.Heard.word(h), y, Me.Bit(lf), t), Y.Areas(links, o), s, bs)) -> {A.Has(Ww.Rs4(links, o, z), 1n, Ww.At(n)) == True{} : Bool}:
  match al:
    case (_, (+a, _)):
      Ww.has.of(1n, Ww.At(n), A.Real(A.Ptr{2n, 0}, Y.Areas(links, o)), Y.Areas(links, o), s, bs, a)

def two(+links: Nat, +o: Nat, +z: Nat, b: Bool) -> {A.Has(Ww.Rs4(links, o, z), 3n, U32.add(2, Me.Bit(b))) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def nine(+links: Nat, +o: Nat, +z: Nat, b: Bool) -> {A.Has(Ww.Rs4(links, o, z), 3n, U32.add(9, Me.Bit(b))) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# LEMMA. All that Park.look reads is as before
def words(+vs: List<&2, U32>, +bs: Mm.Buffers, +cs: Mm.Buffers, +links: Nat, +o: Nat, +rec: Nat, +s: U32, +l: U32, +n: Nat, +b: Bool, +h: Y.Heard, +me: U32, +w: U32, +lf: Bool, +y: U32, +t: U32, +us: V.Facts(), +ps: V.Cells(), +x: U32, +idle: U32, +solo: U32, +parked: U32, +e: {Y.After(n, b, h, me, w, lf, 4, y, t) == R.State{us, ps} : R.State}, +fi: A.Areas.fine(Ww.Rs4(links, o, rec)), +a: Asks(vs, bs, links, o, s, l, n, b, h, me, w, lf, y, t),
    +run: Ran(vs, bs, cs, links, o, l, us), +hn: {A.Has(Ww.Rs4(links, o, rec), 1n, Ww.At(n)) == True{} : Bool}, k: Links(n), al: V.All(Lk.Words(b, x, idle, solo, parked), Lk.Areas(links, rec), s, bs)) -> V.All(Lk.Words(b, x, idle, solo, parked), Lk.Areas(links, rec), s, cs):
  match k al:
    case Tuple{+k1, Tuple{+k2, Tuple{+k3, Tuple{+k4, _}}}} Tuple{+a1, Tuple{+a2, Tuple{+a3, Tuple{+a4, Tuple{+a5, _}}}}}:
      +rs = Ww.Rs4(links, o, rec)
      +ls = Lk.Areas(links, rec)
      +fy = Ww.fine.y(links, o, rec, fi)
      +q5 = U32.add(2, Me.Bit(b))
      (Ww.on(ls, s, 1n, G.At.wait(), A.Real(A.Ptr{2n, 0}, ls), bs, cs, stays(vs, bs, cs, links, o, s, l, n, b, h, me, w, lf, y, t, us, ps, A.Buf(rs, 1n), A.Addr(rs, s, 1n, G.At.wait()), e, fy, a, run, off.link(links, o, rec, s, n, b, h, lf, y, t, G.At.wait(), fi, hn, {==}, {==}, k1)), a1),
        (Ww.on(ls, s, 1n, G.At.idle(), idle, bs, cs, stays(vs, bs, cs, links, o, s, l, n, b, h, me, w, lf, y, t, us, ps, A.Buf(rs, 1n), A.Addr(rs, s, 1n, G.At.idle()), e, fy, a, run, off.link(links, o, rec, s, n, b, h, lf, y, t, G.At.idle(), fi, hn, {==}, {==}, k2)), a2),
          (Ww.on(ls, s, 1n, G.At.solo(), solo, bs, cs, stays(vs, bs, cs, links, o, s, l, n, b, h, me, w, lf, y, t, us, ps, A.Buf(rs, 1n), A.Addr(rs, s, 1n, G.At.solo()), e, fy, a, run, off.link(links, o, rec, s, n, b, h, lf, y, t, G.At.solo(), fi, hn, {==}, {==}, k3)), a3),
            (Ww.on(ls, s, 1n, G.At.park(), parked, bs, cs, stays(vs, bs, cs, links, o, s, l, n, b, h, me, w, lf, y, t, us, ps, A.Buf(rs, 1n), A.Addr(rs, s, 1n, G.At.park()), e, fy, a, run, off.link(links, o, rec, s, n, b, h, lf, y, t, G.At.park(), fi, hn, {==}, {==}, k4)), a4),
              (Ww.on(ls, s, 2n, q5, x, bs, cs, stays(vs, bs, cs, links, o, s, l, n, b, h, me, w, lf, y, t, us, ps, A.Buf(rs, 3n), A.Addr(rs, s, 3n, q5), e, fy, a, run, off.record(links, o, rec, s, n, b, h, lf, y, t, q5, fi, hn, two(links, o, rec, b))), a5), Unit{})))))

# the own work, but for the link 17
def Own(+b: Bool, +u: U32) -> V.Cells():
  [V.Cell{1n, G.At.own(), A.Ptr{2n, 0}}, V.Cell{2n, U32.add(9, Me.Bit(b)), A.Num{u}}]

# LEMMA. And so is the record of the own work. u: what it says
def owns(+vs: List<&2, U32>, +bs: Mm.Buffers, +cs: Mm.Buffers, +links: Nat, +o: Nat, +own: Nat, +s: U32, +l: U32, +n: Nat, +b: Bool, +h: Y.Heard, +me: U32, +w: U32, +lf: Bool, +y: U32, +t: U32, +us: V.Facts(), +ps: V.Cells(), +u: U32, +e: {Y.After(n, b, h, me, w, lf, 4, y, t) == R.State{us, ps} : R.State}, +fi: A.Areas.fine(Ww.Rs4(links, o, own)), +a: Asks(vs, bs, links, o, s, l, n, b, h, me, w, lf, y, t),
    +run: Ran(vs, bs, cs, links, o, l, us), +hn: {A.Has(Ww.Rs4(links, o, own), 1n, Ww.At(n)) == True{} : Bool}, k: Links(n), al: V.All(Own(b, u), P.Areas(links, own), s, bs)) -> V.All(Own(b, u), P.Areas(links, own), s, cs):
  match k al:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, +k5}}}} Tuple{+a1, Tuple{+a2, _}}:
      +rs = Ww.Rs4(links, o, own)
      +ls = P.Areas(links, own)
      +fy = Ww.fine.y(links, o, own, fi)
      +q9 = U32.add(9, Me.Bit(b))
      (Ww.on(ls, s, 1n, G.At.own(), A.Real(A.Ptr{2n, 0}, ls), bs, cs, stays(vs, bs, cs, links, o, s, l, n, b, h, me, w, lf, y, t, us, ps, A.Buf(rs, 1n), A.Addr(rs, s, 1n, G.At.own()), e, fy, a, run, off.link(links, o, own, s, n, b, h, lf, y, t, G.At.own(), fi, hn, {==}, {==}, k5)), a1),
        (Ww.on(ls, s, 2n, q9, u, bs, cs, stays(vs, bs, cs, links, o, s, l, n, b, h, me, w, lf, y, t, us, ps, A.Buf(rs, 3n), A.Addr(rs, s, 3n, q9), e, fy, a, run, off.record(links, o, own, s, n, b, h, lf, y, t, q9, fi, hn, nine(links, o, own, b))), a2), Unit{}))

# From Leave.end on
# -----------------

# the variables that Leave.end sets. q: the lane is free now
def Us(+q: Bool) -> V.Facts():
  Bool.pick(V.Facts(), q, [V.Fact{G.Join(), A.Num{0}}, V.Fact{G.Ripe(), A.Num{0}}, V.Fact{G.Fc(), A.Num{0}}, V.Fact{G.Ent(), A.Num{0}}, V.Fact{G.T(), A.Ptr{2n, 0}}], [V.Fact{G.T(), A.Ptr{2n, 0}}])

def After(+vs: List<&2, U32>, +q: Bool, +links: Nat, +o: Nat) -> List<&2, U32>:
  L.Puts(V.Un(Us(q), Y.Areas(links, o)), vs)

def room(q: Bool, +vs: List<&2, U32>, +links: Nat, +o: Nat, +r: L.Room(vs)) -> L.Room(After(vs, q, links, o)):
  match q:
    case True{}:
      L.room.puts(V.Un(Us(True{}), Y.Areas(links, o)), vs, r)
    case False{}:
      L.room.puts(V.Un(Us(False{}), Y.Areas(links, o)), vs, r)

# the facts of the last part stay
def facts(q: Bool, +vs: List<&2, U32>, +links: Nat, +o: Nat, +rec: Nat, +s: U32, +b: Bool, +sd: U32, +wq: Bool, +r: L.Room(vs), +ha: L.Has.all(Aw.Facts(s, b, sd, wq, links, rec), vs)) -> L.Has.all(Aw.Facts(s, b, sd, wq, links, rec), After(vs, q, links, o)):
  match q:
    case True{}:
      L.keep(Aw.Facts(s, b, sd, wq, links, rec), V.Un(Us(True{}), Y.Areas(links, o)), [G.Join(), G.Ripe(), G.Fc(), G.Ent(), G.T()], vs, r, {==}, {==}, ha, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))
    case False{}:
      L.keep(Aw.Facts(s, b, sd, wq, links, rec), V.Un(Us(False{}), Y.Areas(links, o)), [G.T()], vs, r, {==}, {==}, ha, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))

# the link 17 is 4
def four(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +o: Nat, +s: U32, +l: U32, +n: Nat, +b: Bool, +h: Y.Heard, +me: U32, +w: U32, +lf: Bool, +y: U32, +t: U32, +fi: A.Areas.fine(Y.Areas(links, o)), a: Asks(vs, bs, links, o, s, l, n, b, h, me, w, lf, y, t)) -> {V.Num(Ma.Eq(G.M(G.K(17)), G.K(4)), l, vs, bs) == Some{1} : Maybe<&2, U32>}:
  match a:
    case Tuple{_, Tuple{_, Tuple{+r, Tuple{+ha, Tuple{+a17, _}}}}}:
      R.value(Ma.Eq(G.M(G.K(17)), G.K(4)), l, Nil{}, vs, Y.Facts(s, b, n, me), [V.Cell{1n, 17, A.Num{4}}], bs, Y.Areas(links, o), s, A.Num{1}, r, fi, (ha, ({==}, (V.known(Y.Facts(s, b, n, me), vs, G.Base(), A.Num{s}, Y.Areas(links, o), ha, {==}), (a17, Unit{})))), {==})

# LEMMA. After it the last part begins
def up(+vs: List<&2, U32>, +bs: Mm.Buffers, +cs: Mm.Buffers, +links: Nat, +o: Nat, +l: U32, +me: U32, +sd: U32, +q: Bool, +hm: Bt.Vars.has(vs, G.Me(), me), +hs: Bt.Vars.has(vs, G.Aside(), sd), +hz: {W.Is.lent(me, sd) == True{} : Bool}, +h4: {V.Num(Ma.Eq(G.M(G.K(17)), G.K(4)), l, vs, bs) == Some{1} : Maybe<&2, U32>}, +run: Ran(vs, bs, cs, links, o, l, Us(q))) ->
    {T.Code(W.Second(), l, vs, bs) == T.Code(P.Part(), l, After(vs, q, links, o), cs) : Maybe<&2, Me.St>}:
  Equal.trans(Maybe<&2, Me.St>, T.Code(W.Second(), l, vs, bs), T.Code(T.Then(G.Leave.end(), W.Part()), l, vs, bs), T.Code(P.Part(), l, After(vs, q, links, o), cs), Ws.left.up(vs, bs, l, me, sd, hm, hs, hz, h4),
    Equal.trans(Maybe<&2, Me.St>, T.Code(T.Then(G.Leave.end(), W.Part()), l, vs, bs), T.Goes(T.Code(G.Leave.end(), l, vs, bs), W.Part(), l), T.Code(P.Part(), l, After(vs, q, links, o), cs), T.then(G.Leave.end(), W.Part(), l, vs, bs, {==}),
      Equal.cong(Maybe<&2, Me.St>, Maybe<&2, Me.St>, m => T.Goes(m, W.Part(), l), T.Code(G.Leave.end(), l, vs, bs), Some{Me.St{After(vs, q, links, o), cs}}, run)))

# Without a result
# ----------------

# the lane was in the last dispatch, and the bank says that it left: it is free now
def Free(+me: U32, +w: U32, +lf: Bool) -> Bool:
  Y.Here(me, w) && lf

# what the word 17 is then
def Does(+q: Bool) -> U32:
  Bool.pick(U32, q, 0, 4)

def does.no(q: Bool) -> {U32.is_eq(Does(q), 1) == False{} : Bool}:
  match q:
    case True{}:
      {==}
    case False{}:
      {==}

# the words of the last entry but for the link 17
def Tail(+n: Nat, +b: Bool, +z: U32, +y: U32, +lf: U32, +t: U32) -> V.Cells():
  [V.Cell{1n, Ww.At(n), A.Ptr{2n, 0}}, V.Cell{2n, 2, A.Num{Y.At0(b, z, y)}}, V.Cell{2n, 3, A.Num{Y.At0(Bool.not(b), z, y)}}, V.Cell{2n, 6, A.Num{Y.At0(b, lf, t)}}, V.Cell{2n, 7, A.Num{Y.At0(Bool.not(b), lf, t)}}]

# THE END. cs: the memory after Leave.end, with all its words; then the look
def None(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +o: Nat, +rec: Nat, +s: U32, +l: U32, +n: Nat, +b: Bool, +me: U32, +w: U32, +lf: Bool, +y: U32, +t: U32, +wq: Bool, +x: U32, +idle: U32, +solo: U32, +parked: U32, +i: U32, +j: U32) -> Data:
  +q = Free(me, w, lf)
  Sigma<&2, &2, Mm.Buffers, cs => K.P2(Ran(vs, bs, cs, links, o, l, Us(q)), K.P2(V.All(Y.Words(n, b, Does(q), 0, y, Me.Bit(lf), Bool.pick(U32, q, 1, t)), Y.Areas(links, o), s, cs),
    R.Ends(T.Code(W.Second(), l, vs, bs), Lk.After(b, x, Me.Bit(wq), U32.add(idle, 1), solo, parked), L.Puts(Aw.Off(), After(vs, q, links, o)), Lk.Facts(s, b, Me.Bit(wq)), cs, Lk.Areas(links, rec), s, i, j)))>

def none.from(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +o: Nat, +rec: Nat, +s: U32, +l: U32, +n: Nat, +b: Bool, +me: U32, +w: U32, +lf: Bool, +y: U32, +t: U32, +sd: U32, +wq: Bool, +x: U32, +idle: U32, +solo: U32, +parked: U32, +i: U32, +j: U32, +hz: {W.Is.lent(me, sd) == True{} : Bool}, +hs: {U32.is_ne(sd, 0) == True{} : Bool}, +fi: A.Areas.fine(Ww.Rs4(links, o, rec)), +hm: Bt.Vars.has(vs, G.Me(), me), +ha: L.Has.all(Aw.Facts(s, b, sd, wq, links, rec), vs), +r: L.Room(vs), +h1: L.Yes(Nat.is_le(1n, n)), +h8: L.Yes(Nat.is_le(n, 8n)),
    +a: Asks(vs, bs, links, o, s, l, n, b, Y.Heard.none{}, me, w, lf, y, t), +hn: {A.Has(Ww.Rs4(links, o, rec), 1n, Ww.At(n)) == True{} : Bool}, +al: V.All(Lk.Words(b, x, idle, solo, parked), Lk.Areas(links, rec), s, bs), +mi: R.Miss(Lk.Words(b, x, idle, solo, parked), Lk.Areas(links, rec), s, i, j),
    u: R.Ends(T.Code(G.Leave.end(), l, vs, bs), R.State{Us(Free(me, w, lf)), Y.Words(n, b, Does(Free(me, w, lf)), 0, y, Me.Bit(lf), Bool.pick(U32, Free(me, w, lf), 1, t))}, vs, Y.Facts(s, b, n, me), bs, Y.Areas(links, o), s, 2, 0)) -> None(vs, bs, links, o, rec, s, l, n, b, me, w, lf, y, t, wq, x, idle, solo, parked, i, j):
  match u:
    case (+cs, (+run, ((_, (_, (_, +ap))), _))):
      +q = Free(me, w, lf)
      +w1 = After(vs, q, links, o)
      +fy = Ww.fine.y(links, o, rec, fi)
      +fl = Aw.fine.rec(links, o, rec, fi)
      +rs = Lk.Areas(links, rec)
      +ps = Y.Words(n, b, Does(q), 0, y, Me.Bit(lf), Bool.pick(U32, q, 1, t))
      (cs, (run, (ap, (%Equal.sym(Maybe<&2, Me.St>, T.Code(W.Second(), l, vs, bs), T.Code(P.Part(), l, w1, cs), up(vs, bs, cs, links, o, l, me, sd, q, hm, V.known(P.Facts(s, b, sd, 0, Me.Bit(wq)), vs, G.Aside(), A.Num{sd}, rs, ha, {==}), hz, four(vs, bs, links, o, s, l, n, b, Y.Heard.none{}, me, w, lf, y, t, fy, a), run)) :
          R.Ends(_, Lk.After(b, x, Me.Bit(wq), U32.add(idle, 1), solo, parked), L.Puts(Aw.Off(), w1), Lk.Facts(s, b, Me.Bit(wq)), cs, rs, s, i, j);
        Aw.rests(w1, cs, links, rec, s, l, b, Does(q), sd, wq, x, idle, solo, parked, i, j, does.no(q), hs, fl, Ww.fine.few(links, o, rec, fi), room(q, vs, links, o, r), facts(q, vs, links, o, rec, s, b, sd, wq, r, ha),
          K.p2.fst(V.Holds(1n, 17, Does(q), rs, s, cs), V.All(Tail(n, b, 0, y, Me.Bit(lf), Bool.pick(U32, q, 1, t)), Y.Areas(links, o), s, cs), ap),
          words(vs, bs, cs, links, o, rec, s, l, n, b, Y.Heard.none{}, me, w, lf, y, t, Us(q), ps, x, idle, solo, parked, {==}, fi, a, run, hn, links.no(n, h1, h8), al), mi)))))

def entry.of(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +o: Nat, +z: Nat, +s: U32, +l: U32, +n: Nat, +b: Bool, +h: Y.Heard, +me: U32, +w: U32, +lf: Bool, +y: U32, +t: U32, a: Asks(vs, bs, links, o, s, l, n, b, h, me, w, lf, y, t)) -> {A.Has(Ww.Rs4(links, o, z), 1n, Ww.At(n)) == True{} : Bool}:
  match a:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, al}}}}:
      has.entry(links, o, z, n, b, h, lf, y, t, s, bs, al)

def range(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +o: Nat, +s: U32, +l: U32, +n: Nat, +b: Bool, +h: Y.Heard, +me: U32, +w: U32, +lf: Bool, +y: U32, +t: U32, a: Asks(vs, bs, links, o, s, l, n, b, h, me, w, lf, y, t)) -> K.P2(K.P2(L.Yes(Nat.is_le(1n, n)), L.Yes(Nat.is_le(n, 8n))), L.Room(vs)):
  match a:
    case Tuple{h, Tuple{_, Tuple{r, _}}}:
      (h, r)

# LEMMA. No result: the lane is free, or waits on, and it looks at its place
def none(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +o: Nat, +rec: Nat, +s: U32, +l: U32, +n: Nat, +b: Bool, +me: U32, +w: U32, +lf: Bool, +y: U32, +t: U32, +sd: U32, +wq: Bool, +x: U32, +idle: U32, +solo: U32, +parked: U32, +i: U32, +j: U32, +hz: {W.Is.lent(me, sd) == True{} : Bool}, +hs: {U32.is_ne(sd, 0) == True{} : Bool}, +fi: A.Areas.fine(Ww.Rs4(links, o, rec)), +hm: Bt.Vars.has(vs, G.Me(), me), +ha: L.Has.all(Aw.Facts(s, b, sd, wq, links, rec), vs),
    +a: Asks(vs, bs, links, o, s, l, n, b, Y.Heard.none{}, me, w, lf, y, t), +al: V.All(Lk.Words(b, x, idle, solo, parked), Lk.Areas(links, rec), s, bs), +mi: R.Miss(Lk.Words(b, x, idle, solo, parked), Lk.Areas(links, rec), s, i, j)) -> None(vs, bs, links, o, rec, s, l, n, b, me, w, lf, y, t, wq, x, idle, solo, parked, i, j):
  +q = Free(me, w, lf)
  +ps = Y.Words(n, b, Does(q), 0, y, Me.Bit(lf), Bool.pick(U32, q, 1, t))
  +g = range(vs, bs, links, o, s, l, n, b, Y.Heard.none{}, me, w, lf, y, t, a)
  +h1 = K.p2.fst(L.Yes(Nat.is_le(1n, n)), L.Yes(Nat.is_le(n, 8n)), K.p2.fst(K.P2(L.Yes(Nat.is_le(1n, n)), L.Yes(Nat.is_le(n, 8n))), L.Room(vs), g))
  +h8 = K.p2.snd(L.Yes(Nat.is_le(1n, n)), L.Yes(Nat.is_le(n, 8n)), K.p2.fst(K.P2(L.Yes(Nat.is_le(1n, n)), L.Yes(Nat.is_le(n, 8n))), L.Room(vs), g))
  +r = K.p2.snd(K.P2(L.Yes(Nat.is_le(1n, n)), L.Yes(Nat.is_le(n, 8n))), L.Room(vs), g)
  none.from(vs, bs, links, o, rec, s, l, n, b, me, w, lf, y, t, sd, wq, x, idle, solo, parked, i, j, hz, hs, fi, hm, ha, r, h1, h8, a, entry.of(vs, bs, links, o, rec, s, l, n, b, Y.Heard.none{}, me, w, lf, y, t, a), al, mi,
    runs(vs, bs, links, o, s, l, n, b, Y.Heard.none{}, me, w, lf, y, t, Us(q), ps, 2, 0, {==}, Ww.fine.y(links, o, rec, fi), a, Sp.misses(Y.Words(n, b, 4, 0, y, Me.Bit(lf), t), Y.Areas(links, o), s)))

# With a result
# -------------

# there is one, or there will never be one
def Told(h: Y.Heard) -> Bool:
  match h:
    case Y.Heard.none{}:
      False{}
    case Y.Heard.value{}:
      True{}
    case Y.Heard.never{}:
      True{}

def told(h: Y.Heard, +n: Nat, +b: Bool, +me: U32, +w: U32, +lf: Bool, +y: U32, +t: U32, e: {Told(h) == True{} : Bool}) -> {Y.After(n, b, h, me, w, lf, 4, y, t) == R.State{Us(False{}), Y.Words(n, b, 1, Y.Heard.word(h), y, Me.Bit(lf), t)} : R.State}:
  match h e:
    case Y.Heard.none{} +e0:
      K.ff({Y.After(n, b, Y.Heard.none{}, me, w, lf, 4, y, t) == R.State{Us(False{}), Y.Words(n, b, 1, 0, y, Me.Bit(lf), t)} : R.State}, e0)
    case Y.Heard.value{} _:
      {==}
    case Y.Heard.never{} _:
      {==}

# THE END. cs: the memory after Leave.end, with all its words. Then the lane is at work, as Aw.Works says. u: what the record of its own work says
def Value(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +o: Nat, +own: Nat, +rec: Nat, +s: U32, +l: U32, +n: Nat, +b: Bool, +h: Y.Heard, +lf: Bool, +y: U32, +t: U32, +u: U32, +sd: U32, +wq: Bool, +x: U32, +idle: U32, +solo: U32, +parked: U32, +i: U32, +j: U32) -> Data:
  Sigma<&2, &2, Mm.Buffers, cs => K.P2(Ran(vs, bs, cs, links, o, l, Us(False{})), K.P2(V.All(Y.Words(n, b, 1, Y.Heard.word(h), y, Me.Bit(lf), t), Y.Areas(links, o), s, cs),
    K.P2({T.Code(W.Second(), l, vs, bs) == T.Code(P.Part(), l, After(vs, False{}, links, o), cs) : Maybe<&2, Me.St>}, Aw.Works(After(vs, False{}, links, o), cs, links, own, rec, s, l, b, u, sd, wq, x, idle, solo, parked, i, j))))>

def value.from(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +o: Nat, +own: Nat, +rec: Nat, +s: U32, +l: U32, +n: Nat, +b: Bool, +h: Y.Heard, +me: U32, +w: U32, +lf: Bool, +y: U32, +t: U32, +u: U32, +sd: U32, +wq: Bool, +x: U32, +idle: U32, +solo: U32, +parked: U32, +i: U32, +j: U32, +e: {Y.After(n, b, h, me, w, lf, 4, y, t) == R.State{Us(False{}), Y.Words(n, b, 1, Y.Heard.word(h), y, Me.Bit(lf), t)} : R.State}, +hz: {W.Is.lent(me, sd) == True{} : Bool}, +hs: {U32.is_ne(sd, 0) == True{} : Bool},
    +fr: A.Areas.fine(Ww.Rs4(links, o, rec)), +fo: A.Areas.fine(Ww.Rs4(links, o, own)), +f4: A.Areas.fine(Aw.Four(links, own, rec)), +hm: Bt.Vars.has(vs, G.Me(), me), +ha: L.Has.all(Aw.Facts(s, b, sd, wq, links, rec), vs), +r: L.Room(vs), +h1: L.Yes(Nat.is_le(1n, n)), +h8: L.Yes(Nat.is_le(n, 8n)), +a: Asks(vs, bs, links, o, s, l, n, b, h, me, w, lf, y, t),
    +ao: V.All(Own(b, u), P.Areas(links, own), s, bs), +al: V.All(Lk.Words(b, x, idle, solo, parked), Lk.Areas(links, rec), s, bs), +mi: R.Miss(Lk.Words(b, x, idle, solo, parked), Lk.Areas(links, rec), s, i, j),
    v: R.Ends(T.Code(G.Leave.end(), l, vs, bs), R.State{Us(False{}), Y.Words(n, b, 1, Y.Heard.word(h), y, Me.Bit(lf), t)}, vs, Y.Facts(s, b, n, me), bs, Y.Areas(links, o), s, 2, 0)) -> Value(vs, bs, links, o, own, rec, s, l, n, b, h, lf, y, t, u, sd, wq, x, idle, solo, parked, i, j):
  match v:
    case (+cs, (+run, ((_, (_, (_, +ap))), _))):
      +w1 = After(vs, False{}, links, o)
      +fy = Ww.fine.y(links, o, rec, fr)
      +rs = Lk.Areas(links, rec)
      +ps = Y.Words(n, b, 1, Y.Heard.word(h), y, Me.Bit(lf), t)
      +kn = links.no(n, h1, h8)
      (cs, (run, (ap, (up(vs, bs, cs, links, o, l, me, sd, False{}, hm, V.known(P.Facts(s, b, sd, 0, Me.Bit(wq)), vs, G.Aside(), A.Num{sd}, rs, ha, {==}), hz, four(vs, bs, links, o, s, l, n, b, h, me, w, lf, y, t, fy, a), run),
        Aw.works(w1, cs, links, own, rec, s, l, b, u, sd, wq, x, idle, solo, parked, i, j, hs, f4, room(False{}, vs, links, o, r), facts(False{}, vs, links, o, rec, s, b, sd, wq, r, ha),
          (K.p2.fst(V.Holds(1n, 17, 1, rs, s, cs), V.All(Tail(n, b, Y.Heard.word(h), y, Me.Bit(lf), t), Y.Areas(links, o), s, cs), ap), owns(vs, bs, cs, links, o, own, s, l, n, b, h, me, w, lf, y, t, Us(False{}), ps, u, e, fo, a, run, entry.of(vs, bs, links, o, own, s, l, n, b, h, me, w, lf, y, t, a), kn, ao)),
          words(vs, bs, cs, links, o, rec, s, l, n, b, h, me, w, lf, y, t, Us(False{}), ps, x, idle, solo, parked, e, fr, a, run, entry.of(vs, bs, links, o, rec, s, l, n, b, h, me, w, lf, y, t, a), kn, al), mi)))))

# LEMMA. A result: the lane is at work again
def value(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +o: Nat, +own: Nat, +rec: Nat, +s: U32, +l: U32, +n: Nat, +b: Bool, +h: Y.Heard, +me: U32, +w: U32, +lf: Bool, +y: U32, +t: U32, +u: U32, +sd: U32, +wq: Bool, +x: U32, +idle: U32, +solo: U32, +parked: U32, +i: U32, +j: U32, +hh: {Told(h) == True{} : Bool}, +hz: {W.Is.lent(me, sd) == True{} : Bool}, +hs: {U32.is_ne(sd, 0) == True{} : Bool},
    +fr: A.Areas.fine(Ww.Rs4(links, o, rec)), +fo: A.Areas.fine(Ww.Rs4(links, o, own)), +f4: A.Areas.fine(Aw.Four(links, own, rec)), +hm: Bt.Vars.has(vs, G.Me(), me), +ha: L.Has.all(Aw.Facts(s, b, sd, wq, links, rec), vs), +a: Asks(vs, bs, links, o, s, l, n, b, h, me, w, lf, y, t),
    +ao: V.All(Own(b, u), P.Areas(links, own), s, bs), +al: V.All(Lk.Words(b, x, idle, solo, parked), Lk.Areas(links, rec), s, bs), +mi: R.Miss(Lk.Words(b, x, idle, solo, parked), Lk.Areas(links, rec), s, i, j)) -> Value(vs, bs, links, o, own, rec, s, l, n, b, h, lf, y, t, u, sd, wq, x, idle, solo, parked, i, j):
  +ps = Y.Words(n, b, 1, Y.Heard.word(h), y, Me.Bit(lf), t)
  +e = told(h, n, b, me, w, lf, y, t, hh)
  +g = range(vs, bs, links, o, s, l, n, b, h, me, w, lf, y, t, a)
  +h1 = K.p2.fst(L.Yes(Nat.is_le(1n, n)), L.Yes(Nat.is_le(n, 8n)), K.p2.fst(K.P2(L.Yes(Nat.is_le(1n, n)), L.Yes(Nat.is_le(n, 8n))), L.Room(vs), g))
  +h8 = K.p2.snd(L.Yes(Nat.is_le(1n, n)), L.Yes(Nat.is_le(n, 8n)), K.p2.fst(K.P2(L.Yes(Nat.is_le(1n, n)), L.Yes(Nat.is_le(n, 8n))), L.Room(vs), g))
  +r = K.p2.snd(K.P2(L.Yes(Nat.is_le(1n, n)), L.Yes(Nat.is_le(n, 8n))), L.Room(vs), g)
  value.from(vs, bs, links, o, own, rec, s, l, n, b, h, me, w, lf, y, t, u, sd, wq, x, idle, solo, parked, i, j, e, hz, hs, fr, fo, f4, hm, ha, r, h1, h8, a, ao, al, mi,
    runs(vs, bs, links, o, s, l, n, b, h, me, w, lf, y, t, Us(False{}), ps, 2, 0, e, Ww.fine.y(links, o, rec, fr), a, Sp.misses(Y.Words(n, b, 4, Y.Heard.word(h), y, Me.Bit(lf), t), Y.Areas(links, o), s)))
