import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/drops.bend as D
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/group_quits.bend as Gq
import ./lanes_links.bend as Ln
import ./lanes_leave.bend as Lv
import ./lanes_state.bend as S
import ./lanes_jumps.bend as J
import ./lanes_say.bend as Sy
import ./lanes_steps.bend as Ts
import ./lanes_fails.bend as F
import ./lanes_gives_back.bend as B
import ./lanes_places.bend as P
import ./lanes_failed.bend as Fd

# From a call without a result to a lane without work
# =====================================================
#
# The call of an offer returns to nobody: it has no result, or there is no more memory. The turn that comes to this return is the last one (lent of ../../Machine/proofs/group_quits.bend): the lane has failed, and
# writes whether its piece is full. Then the dispatch ends, and the lane gives its work back (./lanes_failed.bend).

# the variables at the end of the turn. zs: those before its operation; nx: the next instruction; left: how many turns there were
def Us(b: Bool, +nx: U32, +left: U32) -> Le.Sets():
  match b:
    case True{}:
      [Le.Known{Ma.Left(), U32.sub(left, 1)}, Le.Known{Ma.Pc(), nx}, Le.Known{Ma.Run(), 0}, Le.Known{G.Fail(), 1}]
    case False{}:
      [Le.Known{Ma.Run(), 0}, Le.Known{Ma.Pc(), nx}, Le.Known{Ma.Run(), 0}, Le.Known{G.Fail(), 1}]

def Last(+xs: Gt.Vars(), +more: Gt.Vars(), +nx: U32, +left: U32) -> Gt.Vars():
  Gt.Lane.vars(Gq.Tail.vars(Me.With(U32, xs, Ma.Run(), 0, 0), nx, left), Gq.Own.up(more))

def has(+vs: Gt.Vars(), +i: U32, +full: Gt.Full(vs), h: Sc.Yes(Gt.Has(Gt.First(), i, 0))) -> Sc.Yes(Gt.Has(Gt.Shape(vs), i, 0)):
  %Equal.sym(Gt.Vars(), Gt.Shape(vs), Gt.First(), full) : Sc.Yes(Gt.Has(_, i, 0))
  h

def full.with(+vs: Gt.Vars(), +i: U32, +x: U32, +full: Gt.Full(vs)) -> Gt.Full(Me.With(U32, vs, i, 0, x)):
  Equal.trans(Gt.Vars(), Gt.Shape(Me.With(U32, vs, i, 0, x)), Gt.Shape(vs), Gt.First(), Gt.shape.with(vs, i, 0, x), full)

def two.more(+ys: Gt.Vars(), +more: Gt.Vars(), +zs: Gt.Vars(), +i: U32, +nx: U32, +x: U32, +full: Gt.Full(ys), +hi: Sc.Yes(Gt.Has(Gt.First(), i, 0)), +e: {zs == Gt.Lane.vars(ys, more) : Gt.Vars()}) ->
    {Gt.Lane.vars(Me.With(U32, Me.With(U32, ys, Ma.Pc(), 0, nx), i, 0, x), more) == Me.With(U32, Me.With(U32, zs, Ma.Pc(), 0, nx), i, 0, x) : Gt.Vars()}:
  +ps = Me.With(U32, ys, Ma.Pc(), 0, nx)
  %Equal.sym(Gt.Vars(), zs, Gt.Lane.vars(ys, more), e) : {Gt.Lane.vars(Me.With(U32, ps, i, 0, x), more) == Me.With(U32, Me.With(U32, _, Ma.Pc(), 0, nx), i, 0, x) : Gt.Vars()}
  %Equal.sym(Gt.Vars(), Me.With(U32, Gt.Lane.vars(ys, more), Ma.Pc(), 0, nx), Gt.Lane.vars(ps, more), Gt.with.app(ys, more, Ma.Pc(), 0, nx, has(ys, Ma.Pc(), full, {==}))) : {Gt.Lane.vars(Me.With(U32, ps, i, 0, x), more) == Me.With(U32, _, i, 0, x) : Gt.Vars()}
  Equal.sym(Gt.Vars(), Me.With(U32, Gt.Lane.vars(ps, more), i, 0, x), Gt.Lane.vars(Me.With(U32, ps, i, 0, x), more), Gt.with.app(ps, more, i, 0, x, has(ps, i, full.with(ys, Ma.Pc(), nx, full), hi)))

def last.if(b: Bool, +xs: Gt.Vars(), +more: Gt.Vars(), +nx: U32, +left: U32, +full: Gt.Full(xs), +e: {U32.is_ne(left, 0) == b : Bool}) -> {Last(xs, more, nx, left) == Le.Puts(Us(b, nx, left), Gt.Lane.vars(xs, more)) : Gt.Vars()}:
  match b:
    case True{}:
      +ys = Me.With(U32, xs, Ma.Run(), 0, 0)
      %Equal.sym(Bool, U32.is_ne(left, 0), True{}, e) : {Gt.Lane.vars(Bool.pick(Gt.Vars(), _, Me.With(U32, Me.With(U32, ys, Ma.Pc(), 0, nx), Ma.Left(), 0, U32.sub(left, 1)), Me.With(U32, Me.With(U32, ys, Ma.Pc(), 0, nx), Ma.Run(), 0, 0)), Gq.Own.up(more)) == Le.Puts(Us(True{}, nx, left), Gt.Lane.vars(xs, more)) : Gt.Vars()}
      two.more(ys, Gq.Own.up(more), Gq.Given.up(Gt.Lane.vars(xs, more)), Ma.Left(), nx, U32.sub(left, 1), Gq.full.run(xs, full), {==}, Gq.up.own(xs, more, full))
    case False{}:
      +ys = Me.With(U32, xs, Ma.Run(), 0, 0)
      %Equal.sym(Bool, U32.is_ne(left, 0), False{}, e) : {Gt.Lane.vars(Bool.pick(Gt.Vars(), _, Me.With(U32, Me.With(U32, ys, Ma.Pc(), 0, nx), Ma.Left(), 0, U32.sub(left, 1)), Me.With(U32, Me.With(U32, ys, Ma.Pc(), 0, nx), Ma.Run(), 0, 0)), Gq.Own.up(more)) == Le.Puts(Us(False{}, nx, left), Gt.Lane.vars(xs, more)) : Gt.Vars()}
      two.more(ys, Gq.Own.up(more), Gq.Given.up(Gt.Lane.vars(xs, more)), Ma.Run(), nx, 0, Gq.full.run(xs, full), {==}, Gq.up.own(xs, more, full))

def last(+xs: Gt.Vars(), +more: Gt.Vars(), +nx: U32, +left: U32, +full: Gt.Full(xs)) -> {Last(xs, more, nx, left) == Le.Puts(Us(U32.is_ne(left, 0), nx, left), Gt.Lane.vars(xs, more)) : Gt.Vars()}:
  last.if(U32.is_ne(left, 0), xs, more, nx, left, full, {==})

def known(b: Bool, +zs: List<&2, U32>, +nx: U32, +left: U32, +rl: U32, +c: U32, +fc: U32, +ready: U32, +fail: U32, +me: U32, +aside: U32, +r: Le.Room(zs), k: F.Known(zs, rl, c, fc, ready, fail, me, aside)) -> F.Known(Le.Puts(Us(b, nx, left), zs), rl, c, fc, ready, 1, me, aside):
  match b k:
    case True{} Tuple{hr, (hb, (hf, (hy, (_, (hm, ha)))))}:
      +us = Us(True{}, nx, left)
      (Le.knows(us, zs, G.Rel(), rl, r, {==}, hr), (Le.knows(us, zs, G.Bank(), c, r, {==}, hb), (Le.knows(us, zs, G.Fc(), fc, r, {==}, hf), (Le.knows(us, zs, G.Ready(), ready, r, {==}, hy), (Le.knows(us, zs, G.Fail(), 1, r, {==}, {==}), (Le.knows(us, zs, G.Me(), me, r, {==}, hm), Le.knows(us, zs, G.Aside(), aside, r, {==}, ha)))))))
    case False{} Tuple{hr, (hb, (hf, (hy, (_, (hm, ha)))))}:
      +us = Us(False{}, nx, left)
      (Le.knows(us, zs, G.Rel(), rl, r, {==}, hr), (Le.knows(us, zs, G.Bank(), c, r, {==}, hb), (Le.knows(us, zs, G.Fc(), fc, r, {==}, hf), (Le.knows(us, zs, G.Ready(), ready, r, {==}, hy), (Le.knows(us, zs, G.Fail(), 1, r, {==}, {==}), (Le.knows(us, zs, G.Me(), me, r, {==}, hm), Le.knows(us, zs, G.Aside(), aside, r, {==}, ha)))))))

# The word At.full
# ----------------

def Full(+y: Mm.Buffers, +two: Nat, +x: U32) -> Mm.Buffers:
  St.After([St.Store{0, J.Link.word(two, G.At.full()), x}], y)

# another word stays
def stays(+y: Mm.Buffers, +two: Nat, +x: U32, +b: U32, +j: U32, +i: W.In(y, 0, J.Link.word(two, G.At.full())), +e: {Bool.and(U32.is_eq(0, b), U32.is_eq(J.Link.word(two, G.At.full()), j)) == False{} : Bool}) -> {Me.Read(Full(y, two, x), b, j) == Me.Read(y, b, j) : Maybe<&2, U32>}:
  St.kept([St.Store{0, J.Link.word(two, G.At.full()), x}], y, b, j, (i, Unit{}), (%Equal.sym(Bool, Bool.and(U32.is_eq(0, b), U32.is_eq(J.Link.word(two, G.At.full()), j)), False{}, e) : {Bool.and(Bool.not(_), True{}) == True{} : Bool}; {==}))

def link(+y: Mm.Buffers, +two: Nat, +x: U32, +j: U32, +z: U32, +i: W.In(y, 0, J.Link.word(two, G.At.full())), +e: {U32.is_eq(G.At.full(), j) == False{} : Bool}, h: S.Link.is(y, two, j, z)) -> S.Link.is(Full(y, two, x), two, j, z):
  Equal.trans(Maybe<&2, U32>, Me.Read(Full(y, two, x), 0, J.Link.word(two, j)), Me.Read(y, 0, J.Link.word(two, j)), Some{z}, stays(y, two, x, 0, J.Link.word(two, j), i, Ts.far(Fd.Rl(two), G.At.full(), j, e)), h)

def in(+y: Mm.Buffers, +two: Nat, +x: U32, +b: U32, +j: U32, +i: W.In(y, 0, J.Link.word(two, G.At.full())), h: W.In(y, b, j)) -> W.In(Full(y, two, x), b, j):
  St.after.in([St.Store{0, J.Link.word(two, G.At.full()), x}], y, b, j, (i, Unit{}), h)

def records(es: List<&2, S.Entry>, +y: Mm.Buffers, +two: Nat, +x: U32, +b: U32, +i: W.In(y, 0, J.Link.word(two, G.At.full())), h: Fd.Records.in(es, b, y)) -> Fd.Records.in(es, b, Full(y, two, x)):
  match es h:
    case Nil{} _:
      Unit{}
    case Con{S.Entry.closed{_, _}, +rest} h:
      records(rest, y, two, x, b, i, h)
    case Con{S.Entry{+id, _, _, _}, +rest} Tuple{(f, w), h}:
      ((f, in(y, two, x, 1, D.Place(S.Bytes(id), b), i, w)), records(rest, y, two, x, b, i, h))

def own(+id: Nat, +o: S.Offer, +fs: S.Frames(), +y: Mm.Buffers, +two: Nat, +x: U32, +i: W.In(y, 0, J.Link.word(two, G.At.full())), h: S.Own.at(Some{S.Own{id, o, fs}}, y, two)) -> S.Own.at(Some{S.Own{id, o, fs}}, Full(y, two, x), two):
  match h:
    case (a, (b, c)):
      (link(y, two, x, 64, S.Bytes(id), i, {==}, a), (link(y, two, x, 65, 3, i, {==}, b), link(y, two, x, G.At.own(), S.Bytes(id), i, {==}, c)))

# the 8 places
def places(ws: Lv.Ones(), +y: Mm.Buffers, +two: Nat, +x: U32, +i: W.In(y, 0, J.Link.word(two, G.At.full())), n: {Nat.is_eq(P.Count(ws), 8n) == True{} : Bool}, h: Lv.Entries.at(ws, y, two, 0n)) -> Lv.Entries.at(ws, Full(y, two, x), two, 0n):
  match ws n h:
    case Nil{} n h:
      K.ff(Lv.Entries.at(Nil{}, Full(y, two, x), two, 0n), n)
    case Con{Lv.One{+l0, +h0, +r0, +p0}, Nil{}} n h:
      K.ff(Lv.Entries.at(Con{Lv.One{l0, h0, r0, p0}, Nil{}}, Full(y, two, x), two, 0n), n)
    case Con{Lv.One{+l0, +h0, +r0, +p0}, Con{Lv.One{+l1, +h1, +r1, +p1}, Nil{}}} n h:
      K.ff(Lv.Entries.at(Con{Lv.One{l0, h0, r0, p0}, Con{Lv.One{l1, h1, r1, p1}, Nil{}}}, Full(y, two, x), two, 0n), n)
    case Con{Lv.One{+l0, +h0, +r0, +p0}, Con{Lv.One{+l1, +h1, +r1, +p1}, Con{Lv.One{+l2, +h2, +r2, +p2}, Nil{}}}} n h:
      K.ff(Lv.Entries.at(Con{Lv.One{l0, h0, r0, p0}, Con{Lv.One{l1, h1, r1, p1}, Con{Lv.One{l2, h2, r2, p2}, Nil{}}}}, Full(y, two, x), two, 0n), n)
    case Con{Lv.One{+l0, +h0, +r0, +p0}, Con{Lv.One{+l1, +h1, +r1, +p1}, Con{Lv.One{+l2, +h2, +r2, +p2}, Con{Lv.One{+l3, +h3, +r3, +p3}, Nil{}}}}} n h:
      K.ff(Lv.Entries.at(Con{Lv.One{l0, h0, r0, p0}, Con{Lv.One{l1, h1, r1, p1}, Con{Lv.One{l2, h2, r2, p2}, Con{Lv.One{l3, h3, r3, p3}, Nil{}}}}}, Full(y, two, x), two, 0n), n)
    case Con{Lv.One{+l0, +h0, +r0, +p0}, Con{Lv.One{+l1, +h1, +r1, +p1}, Con{Lv.One{+l2, +h2, +r2, +p2}, Con{Lv.One{+l3, +h3, +r3, +p3}, Con{Lv.One{+l4, +h4, +r4, +p4}, Nil{}}}}}} n h:
      K.ff(Lv.Entries.at(Con{Lv.One{l0, h0, r0, p0}, Con{Lv.One{l1, h1, r1, p1}, Con{Lv.One{l2, h2, r2, p2}, Con{Lv.One{l3, h3, r3, p3}, Con{Lv.One{l4, h4, r4, p4}, Nil{}}}}}}, Full(y, two, x), two, 0n), n)
    case Con{Lv.One{+l0, +h0, +r0, +p0}, Con{Lv.One{+l1, +h1, +r1, +p1}, Con{Lv.One{+l2, +h2, +r2, +p2}, Con{Lv.One{+l3, +h3, +r3, +p3}, Con{Lv.One{+l4, +h4, +r4, +p4}, Con{Lv.One{+l5, +h5, +r5, +p5}, Nil{}}}}}}} n h:
      K.ff(Lv.Entries.at(Con{Lv.One{l0, h0, r0, p0}, Con{Lv.One{l1, h1, r1, p1}, Con{Lv.One{l2, h2, r2, p2}, Con{Lv.One{l3, h3, r3, p3}, Con{Lv.One{l4, h4, r4, p4}, Con{Lv.One{l5, h5, r5, p5}, Nil{}}}}}}}, Full(y, two, x), two, 0n), n)
    case Con{Lv.One{+l0, +h0, +r0, +p0}, Con{Lv.One{+l1, +h1, +r1, +p1}, Con{Lv.One{+l2, +h2, +r2, +p2}, Con{Lv.One{+l3, +h3, +r3, +p3}, Con{Lv.One{+l4, +h4, +r4, +p4}, Con{Lv.One{+l5, +h5, +r5, +p5}, Con{Lv.One{+l6, +h6, +r6, +p6}, Nil{}}}}}}}} n h:
      K.ff(Lv.Entries.at(Con{Lv.One{l0, h0, r0, p0}, Con{Lv.One{l1, h1, r1, p1}, Con{Lv.One{l2, h2, r2, p2}, Con{Lv.One{l3, h3, r3, p3}, Con{Lv.One{l4, h4, r4, p4}, Con{Lv.One{l5, h5, r5, p5}, Con{Lv.One{l6, h6, r6, p6}, Nil{}}}}}}}}, Full(y, two, x), two, 0n), n)
    case Con{Lv.One{+l0, +h0, +r0, +p0}, Con{Lv.One{+l1, +h1, +r1, +p1}, Con{Lv.One{+l2, +h2, +r2, +p2}, Con{Lv.One{+l3, +h3, +r3, +p3}, Con{Lv.One{+l4, +h4, +r4, +p4}, Con{Lv.One{+l5, +h5, +r5, +p5}, Con{Lv.One{+l6, +h6, +r6, +p6}, Con{Lv.One{+l7, +h7, +r7, +p7}, Con{Lv.One{+l8, +h8, +r8, +p8}, +more}}}}}}}}} n h:
      K.ff(Lv.Entries.at(Con{Lv.One{l0, h0, r0, p0}, Con{Lv.One{l1, h1, r1, p1}, Con{Lv.One{l2, h2, r2, p2}, Con{Lv.One{l3, h3, r3, p3}, Con{Lv.One{l4, h4, r4, p4}, Con{Lv.One{l5, h5, r5, p5}, Con{Lv.One{l6, h6, r6, p6}, Con{Lv.One{l7, h7, r7, p7}, Con{Lv.One{l8, h8, r8, p8}, more}}}}}}}}}, Full(y, two, x), two, 0n), n)
    case Con{Lv.One{+l0, +h0, +r0, +p0}, Con{Lv.One{+l1, +h1, +r1, +p1}, Con{Lv.One{+l2, +h2, +r2, +p2}, Con{Lv.One{+l3, +h3, +r3, +p3}, Con{Lv.One{+l4, +h4, +r4, +p4}, Con{Lv.One{+l5, +h5, +r5, +p5}, Con{Lv.One{+l6, +h6, +r6, +p6}, Con{Lv.One{+l7, +h7, +r7, +p7}, Nil{}}}}}}}}} n Tuple{(a0, b0), ((a1, b1), ((a2, b2), ((a3, b3), ((a4, b4), ((a5, b5), ((a6, b6), ((a7, b7), _)))))))}:
      ((link(y, two, x, 64, r0, i, {==}, a0), link(y, two, x, 65, p0, i, {==}, b0)), ((link(y, two, x, 66, r1, i, {==}, a1), link(y, two, x, 67, p1, i, {==}, b1)), ((link(y, two, x, 68, r2, i, {==}, a2), link(y, two, x, 69, p2, i, {==}, b2)), ((link(y, two, x, 70, r3, i, {==}, a3), link(y, two, x, 71, p3, i, {==}, b3)), ((link(y, two, x, 72, r4, i, {==}, a4), link(y, two, x, 73, p4, i, {==}, b4)), ((link(y, two, x, 74, r5, i, {==}, a5), link(y, two, x, 75, p5, i, {==}, b5)), ((link(y, two, x, 76, r6, i, {==}, a6), link(y, two, x, 77, p6, i, {==}, b6)), ((link(y, two, x, 78, r7, i, {==}, a7), link(y, two, x, 79, p7, i, {==}, b7)), Unit{}))))))))

# The law
# -------

# what the turn needs: as lent of ../../Machine/proofs/group_quits.bend. xs, y: after the head of the turn, before a return (69) in the program
def Quits(+vs: Gt.Vars(), +more: Gt.Vars(), +v: Mm.Buffers, +xs: Gt.Vars(), +y: Mm.Buffers, +nx: U32, +left: U32, +t: U32) -> Data:
  Gc.And(Gt.Full(vs), Gc.And(Gt.Own(more, G.Goes(), 0), Gc.And(Gt.Own(more, G.Again(), 0), Gc.And(Gt.Runs(Ks.Turn.head(), 0, 0, vs, v, xs, y), Gc.And(R.Is(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), xs, y, 69), Gc.And(R.Is(Ma.V(Ma.Next()), xs, y, nx), Gc.And(R.Is(Ma.V(Ma.Left()), xs, y, left),
    Gc.And(R.Is(Ma.V(Ma.Many.var()), xs, y, 0), Gc.And(R.Is(Gt.Return.test(), Gt.Lane.vars(xs, more), y, t), {U32.is_ne(t, 0) == True{} : Bool})))))))))

# STATEMENT. The last turn u and the end of the dispatch: the lane has no work and no entry then, its record says 3, and each record that it drops says that nobody needs it. k, b, id, es: as in Failed.law
def Gives.up.law() -> Type:
  @+vs: Gt.Vars() -> @+more: Gt.Vars() -> @+v: Mm.Buffers -> @+xs: Gt.Vars() -> @+y: Mm.Buffers -> @+nx: U32 -> @+left: U32 -> @+t: U32 -> @+bs: Mm.Buffers -> @+two: Nat -> @+l: Nat -> @+id: Nat -> @+o: S.Offer -> @+fs: S.Frames() -> @+es: List<&2, S.Entry> -> @+k: Nat -> @+b: U32 -> @+ready: U32 -> @+fail: U32 -> @+me: U32 -> @+aside: U32 ->
    Quits(vs, more, v, xs, y, nx, left, t) -> {U32.is_ne(U32.or(me, aside), 0) == True{} : Bool} -> Sw.Small(two) -> Le.Room(Gt.Lane.vars(xs, more)) -> F.Known(Gt.Lane.vars(xs, more), Fd.Rl(two), b, Gr.U(k), ready, fail, me, aside) -> S.View.of(bs, l, two, y) -> S.Control.is(y, 0, 0) ->
      S.Own.at(Some{S.Own{id, o, fs}}, y, two) -> S.Offers.at(es, y, two, Gr.U(66n)) -> Gc.Le(1n+List.length(&2, S.Entry, es), 8n) -> Gc.Le(k, 1n+List.length(&2, S.Entry, es)) -> Fd.Records.in(es, b, y) -> {N.fits(Nu.n32(), Fd.End(id)) == True{} : Bool} -> W.In(y, 1, Sy.Note.at(id, b)) ->
        Hp.Ex(Mm.Buffers, u => Hp.Ex(Mm.Buffers, w => Gc.And(Gt.Runs(G.Group.turn(), 0, 0, Gt.Lane.vars(vs, more), v, Last(xs, more, nx, left), u), Gc.And({R.Run(G.Group.end(), 0, 0, Last(xs, more, nx, left), u) == R.Run(B.Rest(), 0, 0, Le.Puts(F.Vars(), Last(xs, more, nx, left)), w) : R.End()},
          Gc.And(Fd.Failed(u, w, False{}, 0, two, id, es, b, Gr.U(k), ready), J.Writes(y, u, [J.Link.word(two, G.At.full())], Nil{}))))))

# Its proof
# ---------

def right(+me: U32, +aside: U32) -> {B.Is.wrong(me, aside, 0) == False{} : Bool}:
  Fd.no.right(U32.is_ne(U32.or(me, aside), 0))

def fail.one(q: Bool) -> {B.Fail(q, 1) == 1 : U32}:
  match q:
    case True{}:
      {==}
    case False{}:
      {==}

def fails(+q: Bool, +me: U32, +aside: U32, +h: {U32.is_ne(U32.or(me, aside), 0) == True{} : Bool}) -> {U32.is_ne(F.Fails(B.Fail(q, 1), me, aside), 0) == True{} : Bool}:
  %Equal.sym(U32, B.Fail(q, 1), 1, fail.one(q)) : {U32.is_ne(F.Fails(_, me, aside), 0) == True{} : Bool}
  %Equal.sym(Bool, U32.is_ne(U32.or(me, aside), 0), True{}, h) : {U32.is_ne(U32.and(1, Me.Bit(_)), 0) == True{} : Bool}
  {==}

def Back(+ws: Gt.Vars(), +u: Mm.Buffers, +q: Bool, +two: Nat, +id: Nat, +es: List<&2, S.Entry>, +b: U32, +k: Nat, +ready: U32) -> Data:
  Hp.Ex(Mm.Buffers, w => Gc.And({R.Run(G.Group.end(), 0, 0, ws, u) == R.Run(B.Rest(), 0, 0, Le.Puts(F.Vars(), B.Vars(q, ws)), w) : R.End()}, Fd.Failed(u, w, q, 0, two, id, es, b, Gr.U(k), ready)))

def ending(+ws: Gt.Vars(), +y: Mm.Buffers, +two: Nat, +x: U32, +id: Nat, +o: S.Offer, +fs: S.Frames(), +es: List<&2, S.Entry>, +k: Nat, +b: U32, +ready: U32, +me: U32, +aside: U32, +i: W.In(y, 0, J.Link.word(two, G.At.full())), +hl: {U32.is_ne(U32.or(me, aside), 0) == True{} : Bool}, +sm: Sw.Small(two), +r: Le.Room(ws), +kn: F.Known(ws, Fd.Rl(two), b, Gr.U(k), ready, 1, me, aside), +hc: S.Control.is(y, 0, 0),
    +ho: S.Own.at(Some{S.Own{id, o, fs}}, y, two), +n8: Gc.Le(1n+List.length(&2, S.Entry, es), 8n), +le: Gc.Le(k, 1n+List.length(&2, S.Entry, es)), +rm: Fd.Records.in(es, b, y), +hi: {N.fits(Nu.n32(), Fd.End(id)) == True{} : Bool}, +w: F.Own.room(Fd.Rl(two), id, b, y),
    h: Hp.Ex(Lv.Ones(), ds => Gc.And({P.Count(List.append(&2, Lv.One, P.Ones(Some{S.Own{id, o, fs}}, es), ds)) == 8n : Nat}, Lv.Entries.at(List.append(&2, Lv.One, P.Ones(Some{S.Own{id, o, fs}}, es), ds), y, two, 0n)))) -> Back(ws, Full(y, two, x), False{}, two, id, es, b, k, ready):
  match w h:
    case Tuple{+w1, (+w2, (+w3, +w4))} Tuple{+ds, (+c, +at)}:
      +u = Full(y, two, x)
      +os = List.append(&2, Lv.One, P.Ones(Some{S.Own{id, o, fs}}, es), ds)
      %right(me, aside) : Back(ws, u, _, two, id, es, b, k, ready)
      Fd.with.places(B.Rest(), ws, u, two, id, o, fs, es, k, b, ready, 1, me, aside, 0, fails(B.Is.wrong(me, aside, 0), me, aside, hl), sm, r, kn,
        Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, 0), Me.Read(y, 0, 0), Some{0}, stays(y, two, x, 0, 0, i, Q.eq.sym(0, J.Link.word(two, G.At.full()), False{}, B.far(two, G.At.full(), sm, {==}))), hc),
        own(id, o, fs, y, two, x, i, ho), n8, le, records(es, y, two, x, b, i, rm), hi,
        (in(y, two, x, 1, Sy.Note.at(id, b), i, w1), (in(y, two, x, 0, U32.add(Fd.Rl(two), G.At.echo()), i, w2), (in(y, two, x, 0, U32.add(Fd.Rl(two), U32.inc(G.At.echo())), i, w3), in(y, two, x, 0, U32.add(Fd.Rl(two), 17), i, w4)))),
        (ds, (c, places(os, y, two, x, i, Fd.is.eight(P.Count(os), c), at))))

def said(+zs: Gt.Vars(), +y: Mm.Buffers, +two: Nat, +b: U32, +fc: U32, +ready: U32, +fail: U32, +me: U32, +aside: U32, +i: W.In(y, 0, J.Link.word(two, G.At.full())), k: F.Known(zs, Fd.Rl(two), b, fc, ready, fail, me, aside)) -> Gq.Full.said(zs, y, Full(y, two, Me.Bit(U32.is_ne(me, 0)))):
  match k:
    case (hr, (_, (_, (_, (_, (hm, _)))))):
      +x = Me.Bit(U32.is_ne(me, 0))
      +j = J.Link.word(two, G.At.full())
      (j, (R.bin(Sh.Bin.add{}, Ma.V(G.Rel()), Ma.K(G.At.full()), zs, y, Fd.Rl(two), G.At.full(), j, hr, {==}, {==}), (x, (R.bin(Sh.Bin.ne{}, Ma.V(G.Me()), Ma.K(0), zs, y, me, 0, x, hm, {==}, {==}), St.do.is(y, 0, j, x, i)))))

def joined(+vs: Gt.Vars(), +more: Gt.Vars(), +v: Mm.Buffers, +xs: Gt.Vars(), +y: Mm.Buffers, +nx: U32, +left: U32, +two: Nat, +x: U32, +id: Nat, +es: List<&2, S.Entry>, +b: U32, +k: Nat, +ready: U32, +i: W.In(y, 0, J.Link.word(two, G.At.full())), +run: Gt.Runs(G.Group.turn(), 0, 0, Gt.Lane.vars(vs, more), v, Last(xs, more, nx, left), Full(y, two, x)), h: Back(Last(xs, more, nx, left), Full(y, two, x), False{}, two, id, es, b, k, ready)) ->
    Hp.Ex(Mm.Buffers, u => Hp.Ex(Mm.Buffers, w => Gc.And(Gt.Runs(G.Group.turn(), 0, 0, Gt.Lane.vars(vs, more), v, Last(xs, more, nx, left), u), Gc.And({R.Run(G.Group.end(), 0, 0, Last(xs, more, nx, left), u) == R.Run(B.Rest(), 0, 0, Le.Puts(F.Vars(), Last(xs, more, nx, left)), w) : R.End()},
      Gc.And(Fd.Failed(u, w, False{}, 0, two, id, es, b, Gr.U(k), ready), J.Writes(y, u, [J.Link.word(two, G.At.full())], Nil{})))))):
  match h:
    case (+w, (e, f)):
      (Full(y, two, x), (w, (run, (e, (f, ([St.Store{0, J.Link.word(two, G.At.full()), x}], ({==}, ((i, Unit{}), (Inl{({==}, Inl{{==}})}, Unit{})))))))))

def of.quits(+vs: Gt.Vars(), +more: Gt.Vars(), +v: Mm.Buffers, +xs: Gt.Vars(), +y: Mm.Buffers, +nx: U32, +left: U32, +t: U32, +bs: Mm.Buffers, +two: Nat, +l: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames(), +es: List<&2, S.Entry>, +k: Nat, +b: U32, +ready: U32, +fail: U32, +me: U32, +aside: U32, +hl: {U32.is_ne(U32.or(me, aside), 0) == True{} : Bool}, +sm: Sw.Small(two), +r: Le.Room(Gt.Lane.vars(xs, more)),
    +kn: F.Known(Gt.Lane.vars(xs, more), Fd.Rl(two), b, Gr.U(k), ready, fail, me, aside), +vw: S.View.of(bs, l, two, y), +hc: S.Control.is(y, 0, 0), +ho: S.Own.at(Some{S.Own{id, o, fs}}, y, two), +hs: S.Offers.at(es, y, two, Gr.U(66n)), +n8: Gc.Le(1n+List.length(&2, S.Entry, es), 8n), +le: Gc.Le(k, 1n+List.length(&2, S.Entry, es)), +rm: Fd.Records.in(es, b, y), +hi: {N.fits(Nu.n32(), Fd.End(id)) == True{} : Bool}, +wn: W.In(y, 1, Sy.Note.at(id, b)), qu: Quits(vs, more, v, xs, y, nx, left, t)) ->
      Hp.Ex(Mm.Buffers, u => Hp.Ex(Mm.Buffers, w => Gc.And(Gt.Runs(G.Group.turn(), 0, 0, Gt.Lane.vars(vs, more), v, Last(xs, more, nx, left), u), Gc.And({R.Run(G.Group.end(), 0, 0, Last(xs, more, nx, left), u) == R.Run(B.Rest(), 0, 0, Le.Puts(F.Vars(), Last(xs, more, nx, left)), w) : R.End()},
        Gc.And(Fd.Failed(u, w, False{}, 0, two, id, es, b, Gr.U(k), ready), J.Writes(y, u, [J.Link.word(two, G.At.full())], Nil{})))))):
  match qu:
    case (+full, (+go, (+ag, (+hh, (+ha, (+hn, (+ht, (+hm, (+hr, +ne))))))))):
      +zs = Gt.Lane.vars(xs, more)
      +x = Me.Bit(U32.is_ne(me, 0))
      +i = {Fd.link.in(bs, two, l, y, U32.to_nat(G.At.full()), Ln.there(bs, two, l, y, U32.to_nat(G.At.full()), {==}, sm, vw)) : W.In(y, 0, J.Link.word(two, G.At.full()))}
      +fx = Gt.wide.full(Ks.Turn.head(), 0, 0, vs, v, xs, y, {==}, full, hh)
      +q = U32.is_ne(left, 0)
      +us = Us(q, nx, left)
      +ls = last(xs, more, nx, left, fx)
      joined(vs, more, v, xs, y, nx, left, two, x, id, es, b, k, ready, i,
        Gq.lent(vs, more, v, xs, y, Full(y, two, x), nx, left, t, full, go, ag, hh, ha, hn, ht, hm, hr, ne, said(zs, y, two, b, Gr.U(k), ready, fail, me, aside, i, kn)),
        (%Equal.sym(Gt.Vars(), Last(xs, more, nx, left), Le.Puts(us, zs), ls) : Back(_, Full(y, two, x), False{}, two, id, es, b, k, ready);
          ending(Le.Puts(us, zs), y, two, x, id, o, fs, es, k, b, ready, me, aside, i, hl, sm, Le.room.puts(us, zs, r), known(q, zs, nx, left, Fd.Rl(two), b, Gr.U(k), ready, fail, me, aside, r, kn), hc, ho, n8, le, rm, hi, Fd.own.room(bs, two, l, y, id, b, sm, vw, wn), P.places()(bs)(two)(l)(y)(Some{S.Own{id, o, fs}})(es)(sm)(vw)(ho)(hs)(n8))))

def gives.up() -> Gives.up.law():
  +vs => +more => +v => +xs => +y => +nx => +left => +t => +bs => +two => +l => +id => +o => +fs => +es => +k => +b => +ready => +fail => +me => +aside => +qu => +hl => +sm => +r => +kn => +vw => +hc => +ho => +hs => +n8 => +le => +rm => +hi => +wn =>
    of.quits(vs, more, v, xs, y, nx, left, t, bs, two, l, id, o, fs, es, k, b, ready, fail, me, aside, hl, sm, r, kn, vw, hc, ho, hs, n8, le, rm, hi, wn, qu)
