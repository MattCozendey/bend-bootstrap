# The first code of the lane machine has a meaning: each lane but the first
# =========================================================================
#
# The part Far of ./start_run.bend: the lane finds the bank, hears of the epoch, says a word again, and reads how large its piece is and what it showed.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/shared/proofs/tree.bend as Tp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as G
import ./group.bend as Sl
import ./floats/numbers.bend as Fn
import ./floats/mul.bend as Fm
import ./operand.bend as O
import ./words.bend as Wo
import ./writes.bend as W
import ./stores.bend as St
import ./lets.bend as Le
import ./passes_step.bend as Ps
import ./passes_count.bend as Pc
import ./park_words.bend as Pw
import ../peers.bend as Pr
import ./assign.bend as A
import ./board_text.bend as Bt
import ./banks_text.bend as T
import ./banks_run.bend as Rn
import ./banks_peers.bend as Pe
import ./banks_hears.bend as He
import ./begins.bend as Bg
import ./places.bend as P
import ./search.bend as Se
import ./width_text.bend as Wt
import ./width.bend as Wd
import ./passes.bend as Pa
import ./passes_code.bend as Pd
import ./park_pass.bend as Pp
import ./park_kept.bend as Pt
import ./sure.bend as Su
import ./rooms.bend as Rs
import ./touched.bend as To
import ./start_means.bend as Sm
import ./park_turn.bend as Tu
import ./park_rows.bend as Pro
import ./start_run.bend as Sr

def Vals() -> Data:
  List<&2, U32>

def See() -> Sh.Code:
  G.Group.slice(G.Epoch.see())

# what the buffers still have after a part
def Lite(+two: Nat, +b: Bool, +u: Nat, +bs: Mm.Buffers) -> Data:
  K.P2(Pw.Room(bs, 0, Su.Need(two)), K.P2({Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, Sr.Says(two, b, u, bs)))

def Kn(+l: Nat, +two: Nat, +w: Nat, +b: Bool) -> Le.Sets():
  Sr.Kz(l, two, w, Me.Bit(b))

# after a code that sets no name of us
def ran.knows(+c: Sh.Code, +us: Le.Sets(), +l: Nat, +two: Nat, +b: Bool, +u: Nat, +vs: Vals(), +bs: Mm.Buffers, +ws: Vals(), +cs: Mm.Buffers, +k: Sr.Knows(us, l, two, vs, bs), +e: {Me.Code.run(c, Gr.U(l), 0, 0, vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}, +o: Sr.Yes(To.Code.leaves(c, Sr.Kept.names(us))), h: Lite(two, b, u, cs)) -> Sr.Knows(us, l, two, ws, cs):
  (r, (t, _)) = h
  Sr.knows.kept(us, l, two, vs, bs, ws, cs, k, Rs.room(c, Gr.U(l), 0, 0, vs, bs, ws, cs, Sr.room.vars(us, l, two, vs, bs, k), e), To.kept(c, Gr.U(l), 0, 0, Sr.Kept.names(us), vs, vs, bs, Me.St{ws, cs}, e, o, To.kept.all(Sr.Kept.names(us), vs)), r, t)

def says.of(+two: Nat, +b: Bool, +u: Nat, +bs: Mm.Buffers, h: Lite(two, b, u, bs)) -> Sr.Says(two, b, u, bs):
  (_, (_, s)) = h
  s

# The last part: two values
# -------------------------

def Pieces() -> Sh.Exp:
  Ma.Shr(Sr.Bank.word(52), 24)

def piece.some(+l: Nat, +two: Nat, +b: Bool, +w: Nat, +vs: Vals(), +bs: Mm.Buffers, +k: Sr.Knows(Kn(l, two, w, b), l, two, vs, bs), +hb: Ps.Held(vs, G.Bank(), Me.Bit(b))) -> Su.Some.of(Me.Exp.eval(Sr.Piece.exp(), Gr.U(l), vs, bs)):
  +n = Gr.U(l)
  +sw = {Sr.bank.some(Kn(l, two, w, b), l, two, vs, bs, n, k, b, 52n, hb, {==}) : Su.Some.of(Me.Exp.eval(Sr.Bank.word(52), n, vs, bs))}
  +sp = {Su.op.sure(Sh.Bin.shr{}, Sr.Bank.word(52), G.K(24), n, vs, bs, sw, (24, {==}), {==}) : Su.Some.of(Me.Exp.eval(Pieces(), n, vs, bs))}
  Su.op.sure(Sh.Bin.shr{}, G.K(64), Ma.And(Pieces(), G.K(31)), n, vs, bs, (64, {==}), Su.op.sure(Sh.Bin.and{}, Pieces(), G.K(31), n, vs, bs, sp, (31, {==}), {==}), {==})

def has.at(+l: Nat, +two: Nat, +b: Bool, +w: Nat, +vs: Vals(), h: Le.Has.all(Kn(l, two, w, b), vs)) -> K.P2(Ps.Held(vs, G.Bank(), Me.Bit(b)), K.P2(Ps.Held(vs, G.Me(), Gr.U(l)), Ps.Held(vs, Ma.Two(), Gr.U(two)))):
  (h1, (_, (_, (h4, (h5, _))))) = h
  (h1, (h5, h4))

def shown.some(+l: Nat, +two: Nat, +b: Bool, +w: Nat, +vs: Vals(), +bs: Mm.Buffers, +k: Sr.Knows(Kn(l, two, w, b), l, two, vs, bs), h: K.P2(Ps.Held(vs, G.Bank(), Me.Bit(b)), K.P2(Ps.Held(vs, G.Me(), Gr.U(l)), Ps.Held(vs, Ma.Two(), Gr.U(two))))) -> Su.Some.of(Me.Exp.eval(Ma.And(Sr.Board.exp(), G.K(29)), Gr.U(l), vs, bs)):
  (+hb, (+hm, +ht)) = h
  Su.op.sure(Sh.Bin.and{}, Sr.Board.exp(), G.K(29), Gr.U(l), vs, bs, Sr.board.some(Kn(l, two, w, b), l, two, vs, bs, Gr.U(l), k, b, hb, hm, ht), (29, {==}), {==})

def held.bank(+l: Nat, +two: Nat, +b: Bool, +w: Nat, +vs: Vals(), h: Le.Has.all(Kn(l, two, w, b), vs)) -> Ps.Held(vs, G.Bank(), Me.Bit(b)):
  (h1, _) = h
  h1

def last.set(+l: Nat, +two: Nat, +b: Bool, +u: Nat, +w: Nat, +vs: Vals(), +bs: Mm.Buffers, +k: Sr.Knows(Kn(l, two, w, b), l, two, vs, bs), +hu: Sr.Says(two, b, u, bs), s: Su.Some.of(Me.Exp.eval(Ma.And(Sr.Board.exp(), G.K(29)), Gr.U(l), vs, bs))) -> Sr.Came(Ma.Let(G.T(), Ma.And(Sr.Board.exp(), G.K(29)), Ma.End()), Kn(l, two, w, b), l, two, b, u, vs, bs):
  (+x, +ex) = s
  (Me.With(U32, vs, G.T(), 0, x), (bs, (Tu.set.of(G.T(), Ma.And(Sr.Board.exp(), G.K(29)), Ma.End(), Gr.U(l), vs, bs, x, ex), (Sr.knows.set(Kn(l, two, w, b), l, two, vs, bs, G.T(), x, k, {==}), hu))))

def came.eq(+c: Sh.Code, +d: Sh.Code, +us: Le.Sets(), +l: Nat, +two: Nat, +b: Bool, +u: Nat, +vs: Vals(), +bs: Mm.Buffers, +ws: Vals(), +cs: Mm.Buffers, +e: {Me.Code.run(c, Gr.U(l), 0, 0, vs, bs) == Me.Code.run(d, Gr.U(l), 0, 0, ws, cs) : Maybe<&2, Me.St>}, r: Sr.Came(d, us, l, two, b, u, ws, cs)) -> Sr.Came(c, us, l, two, b, u, vs, bs):
  (+xs, (+ds, (+f, h))) = r
  (xs, (ds, (Equal.trans(Maybe<&2, Me.St>, Me.Code.run(c, Gr.U(l), 0, 0, vs, bs), Me.Code.run(d, Gr.U(l), 0, 0, ws, cs), Some{Me.St{xs, ds}}, e, f), h)))

def last.shown(+l: Nat, +two: Nat, +b: Bool, +u: Nat, +w: Nat, +vs: Vals(), +bs: Mm.Buffers, +k: Sr.Knows(Kn(l, two, w, b), l, two, vs, bs), +hu: Sr.Says(two, b, u, bs)) -> Sr.Came(Ma.Let(G.T(), Ma.And(Sr.Board.exp(), G.K(29)), Ma.End()), Kn(l, two, w, b), l, two, b, u, vs, bs):
  last.set(l, two, b, u, w, vs, bs, k, hu, shown.some(l, two, b, w, vs, bs, k, has.at(l, two, b, w, vs, Sr.has.of(Kn(l, two, w, b), l, two, vs, bs, k))))

def last.of(+l: Nat, +two: Nat, +b: Bool, +u: Nat, +w: Nat, +vs: Vals(), +bs: Mm.Buffers, +k: Sr.Knows(Kn(l, two, w, b), l, two, vs, bs), +hu: Sr.Says(two, b, u, bs), s: Su.Some.of(Me.Exp.eval(Sr.Piece.exp(), Gr.U(l), vs, bs))) -> Sr.Came(Sr.Far3(), Kn(l, two, w, b), l, two, b, u, vs, bs):
  (+x, +ex) = s
  +d = Ma.Let(G.T(), Ma.And(Sr.Board.exp(), G.K(29)), Ma.End())
  +ws = Me.With(U32, vs, G.Piece(), 0, x)
  came.eq(Sr.Far3(), d, Kn(l, two, w, b), l, two, b, u, vs, bs, ws, bs, Tu.set.of(G.Piece(), Sr.Piece.exp(), d, Gr.U(l), vs, bs, x, ex), last.shown(l, two, b, u, w, ws, bs, Sr.knows.set(Kn(l, two, w, b), l, two, vs, bs, G.Piece(), x, k, {==}), hu))

def last(+l: Nat, +two: Nat, +b: Bool, +u: Nat, +w: Nat, +vs: Vals(), +bs: Mm.Buffers, +k: Sr.Knows(Kn(l, two, w, b), l, two, vs, bs), +hu: Sr.Says(two, b, u, bs)) -> Sr.Came(Sr.Far3(), Kn(l, two, w, b), l, two, b, u, vs, bs):
  last.of(l, two, b, u, w, vs, bs, k, hu, piece.some(l, two, b, w, vs, bs, k, held.bank(l, two, b, w, vs, Sr.has.of(Kn(l, two, w, b), l, two, vs, bs, k))))

# The word that it still says
# ---------------------------

def said.lite(+l: Nat, +two: Nat, +b: Bool, +u: Nat, +bs: Mm.Buffers, +j: U32, +y: U32, h: Sm.Facts(l, two, b, u, bs), +hj: W.In(bs, 1, j), +h0: Li.Le(1n, l), +hl: Li.Le(1n+l, 64n)) -> Lite(two, b, u, Sm.Put(St.Do(bs, 1, j, y), l, two, 104n, 0)):
  (+r, (t, (s, _))) = h
  +cs = St.Do(bs, 1, j, y)
  +rc = {Pw.room.do(bs, 1, j, y, 0, Su.Need(two), r, hj) : Pw.Room(cs, 0, Su.Need(two))}
  +i = Gr.U(Sm.Spot(l, two, 104n))
  +hi = Sm.spot.in(l, two, 104n, cs, rc, hl, {==})
  +m = Nat.add(82n, A.One(b))
  +hm = Sm.one.lt(82n, b, {==})
  (Pw.room.do(cs, 0, i, 0, 0, Su.Need(two), rc, hi), (Equal.trans(Maybe<&2, U32>, Me.Read(Sm.Put(cs, l, two, 104n, 0), 3, 4), Me.Read(cs, 3, 4), Some{Gr.U(two)}, Su.other.buf(cs, i, 0, hi), Equal.trans(Maybe<&2, U32>, Me.Read(cs, 3, 4), Me.Read(bs, 3, 4), Some{Gr.U(two)}, Pp.stays(bs, 1, j, y, 3, 4, hj, {==}), t)),
    Equal.trans(Maybe<&2, U32>, Bt.Slot(Sm.Put(cs, l, two, 104n, 0), two, 0n, m), Bt.Slot(cs, two, 0n, m), Some{Gr.U(u)}, Sm.slot.near(cs, l, two, 104n, 0, 0n, m, rc, hl, {==}, {==}, hm, Sm.first.ne(l, two, 104n, m, h0, hm)),
      Equal.trans(Maybe<&2, U32>, Bt.Slot(cs, two, 0n, m), Bt.Slot(bs, two, 0n, m), Some{Gr.U(u)}, Pp.stays(bs, 1, j, y, 0, Gr.U(Sm.Spot(0n, two, m)), hj, {==}), s))))

# Say leaves the variables
def Told(+l: Nat, +two: Nat, +b: Bool, +u: Nat, +vs: Vals(), +bs: Mm.Buffers) -> Data:
  Sigma<&2, &2, Mm.Buffers, ds => K.P2({Me.Code.run(Sr.Say(), Gr.U(l), 0, 0, vs, bs) == Some{Me.St{vs, ds}} : Maybe<&2, Me.St>}, Lite(two, b, u, ds))>

def say.write(+us: Le.Sets(), +l: Nat, +two: Nat, +b: Bool, +u: Nat, +vs: Vals(), +bs: Mm.Buffers, +k: Sr.Knows(us, l, two, vs, bs), +h: Sm.Facts(l, two, b, u, bs), +x: U32, +ex: {Me.Exp.eval(Sr.Links.word(104), Gr.U(l), vs, bs) == Some{x} : Maybe<&2, U32>}, +y: U32, +ey: {Me.Exp.eval(Sr.Links.word(105), Gr.U(l), vs, bs) == Some{y} : Maybe<&2, U32>}, +hj: W.In(bs, 1, O.Right(x, 2n)), +h0: Li.Le(1n, l), +hl: Li.Le(1n+l, 64n), +r: Pw.Room(bs, 0, Su.Need(two))) ->
  {Me.Code.run(Sr.Say1(), Gr.U(l), 0, 0, vs, bs) == Some{Me.St{vs, Sm.Put(St.Do(bs, 1, O.Right(x, 2n), y), l, two, 104n, 0)}} : Maybe<&2, Me.St>}:
  +n = Gr.U(l)
  +j = O.Right(x, 2n)
  +cs = St.Do(bs, 1, j, y)
  +d = Ma.Put(0, Sr.Mine(104), G.K(0), Ma.End())
  +e = Nat.mul(l, Sl.Slice.size(two))
  Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Sr.Say1(), n, 0, 0, vs, bs), Me.Code.run(d, n, 0, 0, vs, cs), Some{Me.St{vs, Sm.Put(cs, l, two, 104n, 0)}},
    Tu.put.of(1, Ma.Shr(Sr.Links.word(104), 2), Sr.Links.word(105), d, n, vs, bs, j, y, Pw.op(Sh.Bin.shr{}, Sr.Links.word(104), G.K(2), n, vs, bs, x, 2, j, ex, {==}, Wo.shr(x, 2)), ey, hj),
    Tu.put.of(0, Sr.Mine(104), G.K(0), Ma.End(), n, vs, cs, Gr.U(Sm.Spot(l, two, 104n)), 0,
      Pw.op(Sh.Bin.add{}, G.V(G.Base()), Ma.Add(G.V(G.Rel()), G.K(104)), n, vs, cs, Gr.U(e), Gr.U(Nat.add(Sl.Slice.links(two), 104n)), Gr.U(Sm.Spot(l, two, 104n)), Sr.base.of(us, l, two, vs, bs, k), Pro.link(vs, cs, n, two, 104n, Sr.rel.of(us, l, two, vs, bs, k)), Pw.sum(e, Nat.add(Sl.Slice.links(two), 104n))),
      {==}, Sm.spot.in(l, two, 104n, cs, Pw.room.do(bs, 1, j, y, 0, Su.Need(two), r, hj), hl, {==})))

def lite.of(+l: Nat, +two: Nat, +b: Bool, +u: Nat, +bs: Mm.Buffers, h: Sm.Facts(l, two, b, u, bs)) -> Lite(two, b, u, bs):
  (r, (t, (s, _))) = h
  (r, (t, s))

def say.if(q: Bool, +us: Le.Sets(), +l: Nat, +two: Nat, +b: Bool, +u: Nat, +vs: Vals(), +bs: Mm.Buffers, +k: Sr.Knows(us, l, two, vs, bs), +h: Sm.Facts(l, two, b, u, bs), +x: U32, +ex: {Me.Exp.eval(Sr.Links.word(104), Gr.U(l), vs, bs) == Some{x} : Maybe<&2, U32>}, sy: Sigma<&2, &2, U32, y => Bt.Slot.is(bs, two, l, 105n, y)>, d: Either<&2, &2, {x == 0 : U32}, W.In(bs, 1, O.Right(x, 2n))>, +h0: Li.Le(1n, l), +hl: Li.Le(1n+l, 64n), +e: {U32.is_ne(x, 0) == q : Bool}) -> Told(l, two, b, u, vs, bs):
  match q sy d:
    case True{} Tuple{+y, +ey} Inr{+hj}:
      +n = Gr.U(l)
      +ds = Sm.Put(St.Do(bs, 1, O.Right(x, 2n), y), l, two, 104n, 0)
      (ds, (Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Sr.Say(), n, 0, 0, vs, bs), Me.Code.run(Sr.Say1(), n, 0, 0, vs, bs), Some{Me.St{vs, ds}}, Pw.way(Sr.Links.word(104), Sr.Say1(), Ma.End(), n, vs, bs, x, True{}, ex, e),
        say.write(us, l, two, b, u, vs, bs, k, h, x, ex, y, Sr.word.at(us, l, two, vs, bs, n, k, 105n, y, ey), hj, h0, hl, Sr.room.bufs(us, l, two, vs, bs, k))), said.lite(l, two, b, u, bs, O.Right(x, 2n), y, h, hj, h0, hl)))
    case True{} _ Inl{+z}:
      K.ff(Told(l, two, b, u, vs, bs), (%z : {U32.is_ne(_, 0) == True{} : Bool}; e))
    case False{} _ _:
      (bs, (Pw.way(Sr.Links.word(104), Sr.Say1(), Ma.End(), Gr.U(l), vs, bs, x, False{}, ex, e), lite.of(l, two, b, u, bs, h)))

def echo.of(+l: Nat, +two: Nat, +b: Bool, +u: Nat, +bs: Mm.Buffers, h: Sm.Facts(l, two, b, u, bs)) -> Sm.Echo(bs, two, l):
  (_, (_, (_, e))) = h
  e

def say.of(+us: Le.Sets(), +l: Nat, +two: Nat, +b: Bool, +u: Nat, +vs: Vals(), +bs: Mm.Buffers, +k: Sr.Knows(us, l, two, vs, bs), +h: Sm.Facts(l, two, b, u, bs), s: Sm.Echo(bs, two, l), +h0: Li.Le(1n, l), +hl: Li.Le(1n+l, 64n)) -> Told(l, two, b, u, vs, bs):
  (+x, (+ex, d)) = s
  say.if(U32.is_ne(x, 0), us, l, two, b, u, vs, bs, k, h, x, Sr.word.at(us, l, two, vs, bs, Gr.U(l), k, 104n, x, ex), Sm.slot.some(l, two, 105n, bs, Sr.room.bufs(us, l, two, vs, bs, k), hl, {==}), d, h0, hl, {==})

def say(+us: Le.Sets(), +l: Nat, +two: Nat, +b: Bool, +u: Nat, +vs: Vals(), +bs: Mm.Buffers, +k: Sr.Knows(us, l, two, vs, bs), +h: Sm.Facts(l, two, b, u, bs), +h0: Li.Le(1n, l), +hl: Li.Le(1n+l, 64n)) -> Told(l, two, b, u, vs, bs):
  say.of(us, l, two, b, u, vs, bs, k, h, echo.of(l, two, b, u, bs, h), h0, hl)

def said.then(+l: Nat, +two: Nat, +b: Bool, +u: Nat, +w: Nat, +vs: Vals(), +bs: Mm.Buffers, +k: Sr.Knows(Kn(l, two, w, b), l, two, vs, bs), t: Told(l, two, b, u, vs, bs)) -> Sr.Came(Sr.Far2(), Kn(l, two, w, b), l, two, b, u, vs, bs):
  (+ds, (+e, +h)) = t
  +us = Kn(l, two, w, b)
  came.eq(Sr.Far2(), Sr.Far3(), us, l, two, b, u, vs, bs, vs, ds, Le.seq(Sr.Say(), Sr.Far3(), Gr.U(l), vs, bs, vs, ds, e), last(l, two, b, u, w, vs, ds, ran.knows(Sr.Say(), us, l, two, b, u, vs, bs, vs, ds, k, e, {==}, h), says.of(two, b, u, ds, h)))

# The epoch
# ---------

def see.end(+l: Nat, +two: Nat, +b: Bool, +u: Nat, +w: Nat, +vs: Vals(), +bs: Mm.Buffers, +cs: Mm.Buffers, +k: Sr.Knows(Kn(l, two, w, b), l, two, vs, bs), +h: Sm.Facts(l, two, b, u, cs), +h0: Li.Le(1n, l), +hl: Li.Le(1n+l, 64n), s: Sigma<Vals(), ws => {Me.Code.run(See(), Gr.U(l), 0, 0, vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>} & Bt.Vars.but(He.Kept(), vs, ws)>) -> Sr.Came(Sr.Far1(), Kn(l, two, w, b), l, two, b, u, vs, bs):
  match s:
    case (+ws, (+e, _)):
      +us = Kn(l, two, w, b)
      +k1 = {ran.knows(See(), us, l, two, b, u, vs, bs, ws, cs, k, e, {==}, lite.of(l, two, b, u, cs, h)) : Sr.Knows(us, l, two, ws, cs)}
      came.eq(Sr.Far1(), Sr.Far2(), us, l, two, b, u, vs, bs, ws, cs, Le.seq(See(), Sr.Far2(), Gr.U(l), vs, bs, ws, cs, e), said.then(l, two, b, u, w, ws, cs, k1, say(us, l, two, b, u, ws, cs, k1, h, h0, hl)))

def see.known(+l: Nat, +two: Nat, +b: Bool, +w: Nat, +vs: Vals(), +bs: Mm.Buffers, k: Sr.Knows(Kn(l, two, w, b), l, two, vs, bs)) -> Le.Has.all(He.Known(l, two, b), vs):
  ((_, ((hb, (hr, _)), _)), (h1, _)) = k
  (h1, (hb, (hr, Unit{})))

def see.go(+l: Nat, +two: Nat, +b: Bool, +u: Nat, +w: Nat, +vs: Vals(), +bs: Mm.Buffers, +k: Sr.Knows(Kn(l, two, w, b), l, two, vs, bs), +e: U32, +he: Bt.Slot.is(bs, two, 0n, Nat.add(50n, A.One(b)), e), +f: U32, +hf: Bt.Slot.is(bs, two, l, 47n, f), +h0: Li.Le(1n, l), +hl: Li.Le(1n+l, 64n), s: Sm.Left(T.Heard(U32.is_eq(e, f), bs, two, l, e), l, two, b, u)) -> Sr.Came(Sr.Far1(), Kn(l, two, w, b), l, two, b, u, vs, bs):
  (+cs, (+ec, +h)) = s
  see.end(l, two, b, u, w, vs, bs, cs, k, h, h0, hl, He.hears.of(l, two, b, e, f, vs, bs, cs, Sr.room.vars(Kn(l, two, w, b), l, two, vs, bs, k), see.known(l, two, b, w, vs, bs, k), he, hf, ec))

def see(+l: Nat, +two: Nat, +b: Bool, +u: Nat, +w: Nat, +vs: Vals(), +bs: Mm.Buffers, +k: Sr.Knows(Kn(l, two, w, b), l, two, vs, bs), +h: Sm.Facts(l, two, b, u, bs), sf: Sigma<&2, &2, U32, f => Bt.Slot.is(bs, two, l, 47n, f)>, se: Sigma<&2, &2, U32, e => Bt.Slot.is(bs, two, 0n, Nat.add(50n, A.One(b)), e)>, +h0: Li.Le(1n, l), +hl: Li.Le(1n+l, 64n)) -> Sr.Came(Sr.Far1(), Kn(l, two, w, b), l, two, b, u, vs, bs):
  (+f, +hf) = sf
  (+e, +he) = se
  see.go(l, two, b, u, w, vs, bs, k, e, he, f, hf, h0, hl, Sm.heard(U32.is_eq(e, f), l, two, b, u, e, bs, h, h0, hl))

# The bank
# --------

def bank.known(+l: Nat, +two: Nat, +w: Nat, +x: U32, +vs: Vals(), +bs: Mm.Buffers, k: Sr.Knows(Sr.Kz(l, two, w, x), l, two, vs, bs)) -> Le.Has.all(Con{Le.Known{G.Bank(), x}, Con{Le.Known{Pr.Peer.parent_bit(), T.Highest(l)}, Rn.Known(l, two)}}, vs):
  ((_, ((hb, (hr, _)), _)), (h1, (_, (_, (_, (_, (h6, _))))))) = k
  (h1, (h6, (hb, (hr, Unit{}))))

def drop(+us: Le.Sets(), +i: U32, +x: U32, +l: Nat, +two: Nat, +vs: Vals(), +bs: Mm.Buffers, k: Sr.Knows(Con{Le.Known{i, x}, us}, l, two, vs, bs)) -> Sr.Knows(us, l, two, vs, bs):
  (h, (_, hu)) = k
  (h, hu)

# LEMMA: each lane but the first comes to the end of its part
def far(+l: Nat, +two: Nat, +b: Bool, +u: Nat, +w: Nat, +x: U32, +vs: Vals(), +bs: Mm.Buffers, +k: Sr.Knows(Sr.Kz(l, two, w, x), l, two, vs, bs), +h: Sm.Facts(l, two, b, u, bs), +hx: Bt.Slot.is(bs, two, l, 48n, x), o: T.Bank.of(bs, two, b, l), se: Sigma<&2, &2, U32, e => Bt.Slot.is(bs, two, 0n, Nat.add(50n, A.One(b)), e)>, +h0: Li.Le(1n, l), +hl: Li.Le(1n+l, 64n)) -> Sr.Came(Sr.Far(), Kn(l, two, w, b), l, two, b, u, vs, bs):
  +us = Sr.Kz(l, two, w, x)
  +ws = Me.With(U32, vs, G.Bank(), 0, Me.Bit(b))
  +e = {Rn.bank.of(vs, bs, two, l, b, x, h0, hl, Sr.room.vars(us, l, two, vs, bs, k), bank.known(l, two, w, x, vs, bs, k), hx, o) : {Me.Exp.eval(Rn.Bank.exp(), Gr.U(l), vs, bs) == Some{Me.Bit(b)} : Maybe<&2, U32>}}
  came.eq(Sr.Far(), Sr.Far1(), Kn(l, two, w, b), l, two, b, u, vs, bs, ws, bs, Tu.set.of(G.Bank(), Rn.Bank.exp(), Sr.Far1(), Gr.U(l), vs, bs, Me.Bit(b), e),
    see(l, two, b, u, w, ws, bs, Sr.knows.more(Sr.Kr(l, two, w), l, two, vs, bs, G.Bank(), Me.Bit(b), drop(Sr.Kr(l, two, w), G.Bank(), x, l, two, vs, bs, k), {==}, {==}), h, Sm.slot.some(l, two, 47n, bs, Sr.room.bufs(us, l, two, vs, bs, k), hl, {==}), se, h0, hl))
