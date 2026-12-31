# The call beside, when its value is there
# ========================================
#
# Beside of ../../Machine/group.bend: the lane comes to the call beside, and the lane that had it has given its value: its record says 2 in the bank of this dispatch, or the bit of the entry in Ready is set. Then the last
# entry goes away, and the lane goes on in the frame of the call beside, with the value of the record and the pointer to this frame in the first four words of its own frame, as Ss.Give.call does. gets.law() says it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/double.bend as D0
import ../../../../Shared/proofs/order_inc.bend as Oi
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/words.bend as Wo
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/refs.bend as Rf
import ../../Link/proofs/exp.bend as Ex
import ../../Code/impl.bend as Cd
import ../../tuning.bend as Tune
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw
import ./lanes_holds.bend as H
import ./lanes_apart.bend as A
import ./lanes_jumps.bend as J
import ./lanes_steps.bend as T
import ./lanes_watch.bend as Wa
import ./lanes_frame.bend as Fr
import ./lanes_note_run.bend as Nr
import ../../Machine/impl.bend as Ma
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ./lanes_jumps_proof.bend as Jp
import ./lanes_note_law.bend as Nl
import ../../Machine/proofs/board_text.bend as Bt
import ./lanes_popped.bend as Pd
import ../../Machine/proofs/words_board.bend as Wb
import ./lanes_beside.bend as Be
import ./lanes_pop_last.bend as Pl
import ./lanes_pop.bend as Po
import ./lanes_told.bend as Td
import ./lanes_topped.bend as Td2
import ./lanes_atop.bend as At
import ./lanes_now.bend as Nw
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_beside_none.bend as No
import ./lanes_control.bend as Co
import ./lanes_top.bend as Tp
import ../../../../Shared/proofs/u32.bend as Uw
import ./lanes_beside_alone.bend as Al
import ../../../../Compiler/Native/proofs/view.bend as Nv

# The statement
# -------------

# the value of the entry c is there: j is what the record says, and ready the bits of the lane
def Here(+j: U32, +ready: U32, +c: Nat) -> Data:
  {Bool.or(Uw.Bit(U32.shrn(ready, c)), U32.is_eq(j, 2)) == True{} : Bool}

# the first four words of the frame at f
def Place(+f: Nat, +i: Nat) -> U32:
  Gr.U(Nat.add(i, Nat.double(f)))

def Four(+f: Nat) -> List<&2, U32>:
  [Place(f, 0n), Place(f, 1n), Place(f, 2n), Place(f, 3n)]

def Fours.are(+u: Mm.Buffers, +f: Nat, +a: U32, +b: U32, +c: U32, +d: U32) -> Data:
  Gc.And(S.Control.is(u, Place(f, 0n), a), Gc.And(S.Control.is(u, Place(f, 1n), b), Gc.And(S.Control.is(u, Place(f, 2n), c), S.Control.is(u, Place(f, 3n), d))))

# they are words of the frames of the slice: behind the registers and before the links, and they are there
def Frame.place(+two: Nat, +f: Nat, +v: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Gc.Le(64n, Nat.double(f)), Gc.Le(Nat.add(4n, Nat.double(f)), Sl.Slice.links(two))), Gc.And(W.In(v, 0, Place(f, 0n)), Gc.And(W.In(v, 0, Place(f, 1n)), Gc.And(W.In(v, 0, Place(f, 2n)), W.In(v, 0, Place(f, 3n))))))

def Gets.vars() -> List<&2, U32>:
  List.append(&2, U32, [G.KL(), G.KH(), G.Taken(), Ma.Next(), Ma.Many.var()], J.Beside.vars())

def Got(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +as: List<&2, S.Entry>, +f: Nat, +xl: U32, +xh: U32, +gl: U32, +gh: U32, +at: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +b: U32) -> Type:
  Sigma<List<&2, U32>, ws => Sigma<Mm.Buffers, u => Sigma<List<&2, Nt.Wd>, m => J.Runs(G.Seq(G.Beside(), G.Top.late()), vs, v, ws, u) & J.Tracks(own, as, Nil{}, False{}, False{}, ws, u, n, ms, two, S.Cells.with(cs, m), s) &
    Nw.Room.now(m, s, J.Count(own, as, Nil{})) & Gc.And(S.Vars.has(ws, G.Taken(), 1), Gc.And(S.Vars.has(ws, Ma.Next(), U32.add(at, 1)), S.Vars.has(ws, Ma.Many.var(), 0))) & Fours.are(u, f, xl, xh, gl, gh) & S.Wrote(S.Cells.mem(cs), m, Con{J.Watch.spot(s), J.Told.spots(es)}) &
      J.Sets(vs, ws, Gets.vars()) & J.Writes(v, u, Four(f), List.append(&2, U32, J.Dropped(es, b), J.Top.words(s)))>>>

# STATEMENT. b: the bank; xl, xh: the value in the record; at: the first word of the frame of the call beside, its function
def Gets.law() -> Type:
  @+lane: Nat -> @+own: Maybe<&2, S.Own> -> @+es: List<&2, S.Entry> -> @+as: List<&2, S.Entry> -> @+id: Nat -> @+o: S.Offer -> @+r9: Nc.Beside -> @+fs: S.Frames() -> @+vs: List<&2, U32> -> @+v: Mm.Buffers -> @+n: Lr.Nums -> @+ms: Lw.Marks() -> @+two: Nat -> @+cs: S.Cells -> @+s: S.Space ->
  @+l: U32 -> @+h: U32 -> @+gl: U32 -> @+gh: U32 -> @+b: U32 -> @+j: U32 -> @+ready: U32 -> @+f: Nat -> @+xl: U32 -> @+xh: U32 -> @+at: U32 -> J.Last.given(es, as, id, o, fs) -> {List.length(&2, U32, vs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat} -> Sw.Small(two) -> J.Room(own, es, Nil{}) -> J.Stands(lane, cs, s, v) ->
  J.Tracks(own, es, Nil{}, False{}, True{}, vs, v, n, ms, two, cs, s) -> Nw.Room.now(S.Cells.mem(cs), s, J.Count(own, es, Nil{})) -> S.Vars.has(vs, G.KL(), l) -> S.Vars.has(vs, G.KH(), h) -> S.Vars.has(vs, G.Bank(), b) -> Gc.Alt({b == 0 : U32}, {b == 1 : U32}) -> S.Vars.has(vs, Ma.Fp(), Gr.U(f)) -> Frame.place(two, f, v) ->
  J.Kept.in(es, cs, v) -> J.Walks(vs, v, s, J.Offered(own, as), l, h, gl, gh) -> J.Beside.frame(n, cs, s, r9, fs, gl, gh) -> S.Note.is(v, id, U32.add(2, b), j) -> S.Vars.has(vs, G.Ready(), ready) -> Here(j, ready, J.Offered(own, as)) -> S.Note.is(v, id, 4, xl) -> S.Note.is(v, id, 5, xh) ->
  {Me.Read(v, 1, U32.shrn(gl, 2n)) == Some{at} : Maybe<&2, U32>} -> Got(own, es, as, f, xl, xh, gl, gh, at, vs, v, n, ms, two, cs, s, b)

# The run
# -------

def or.bits(a: Bool, b: Bool) -> {Me.Bin.eval(Sh.Bin.or{}, Me.Bit(a), Me.Bit(b)) == Some{Me.Bit(Bool.or(a, b))} : Maybe<&2, U32>}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def bit.of(+z: U32) -> {U32.and(z, 1) == Me.Bit(Uw.Bit(z)) : U32}:
  K.some.inj(U32, U32.and(z, 1), Me.Bit(Uw.Bit(z)), Nr.one(z))

# what Deliver.last sets before Pop
def Ds(+id: Nat, +j: U32, +xl: U32, +xh: U32) -> Le.Sets():
  [Le.Known{G.KH(), xh}, Le.Known{G.KL(), xl}, Le.Known{G.T(), S.Bytes(id)}, Le.Known{G.J(), j}]

# up to Pop
def first.run(+ws: List<&2, U32>, +v: Mm.Buffers, +two: Nat, +c: Nat, +id: Nat, +g: U32, +bk: U32, +j: U32, +rd: U32, +xl: U32, +xh: U32, +room: Le.Room(ws), +hc8: Gc.Le(1n+c, 8n), +hr: S.Vars.has(ws, G.Rel(), Gr.U(Sl.Slice.links(two))), +he: S.Vars.has(ws, G.Ent(), Gr.U(1n+c)), +hc: S.Vars.has(ws, G.Came(), 1), +hg: S.Vars.has(ws, G.GL(), g), +hp: S.Vars.has(ws, G.Phase(), 1), +hb: S.Vars.has(ws, G.Bank(), bk),
  +hrd: S.Vars.has(ws, G.Ready(), rd), +nz: {U32.is_eq(g, 0) == False{} : Bool}, +l64: S.Link.is(v, two, Pd.At64(c), S.Bytes(id)), +f: {N.fits(Nu.n32(), Nat.mul(8n, id)) == True{} : Bool}, +jn: S.Note.is(v, id, U32.add(2, bk), j), +w: Here(j, rd, c), +x4: S.Note.is(v, id, 4, xl), +x5: S.Note.is(v, id, 5, xh)) ->
  {Me.Code.run(Be.Rest(), 0, 0, 0, ws, v) == Me.Code.run(G.Seq(G.Pop(), G.Deliver()), 0, 0, 0, Le.Puts(Ds(id, j, xl, xh), ws), v) : R.End()}:
  +e = Me.Code.run(G.Seq(G.Pop(), G.Deliver()), 0, 0, 0, Le.Puts(Ds(id, j, xl, xh), ws), v)
  +u1 = {[Le.Known{G.J(), j}] : Le.Sets()}
  +u2 = {Con{Le.Known{G.T(), S.Bytes(id)}, u1} : Le.Sets()}
  +u3 = {Con{Le.Known{G.KL(), xl}, u2} : Le.Sets()}
  +q1 = Uw.Bit(U32.shrn(rd, c))
  +q2 = U32.is_eq(j, 2)
  +ask = {Ma.Join(G.Entry.done(Be.Last()), Ma.Eq(G.V(G.J()), G.K(2))) : Sh.Exp}
  +d2 = {G.Seq(G.Pop(), G.Deliver()) : Sh.Code}
  +d1 = {Ma.Let(G.KH(), G.Rec(G.V(G.T()), G.K(5)), d2) : Sh.Code}
  Be.if.yes(Be.Found(), Sh.Code.if{Ma.Eq(G.V(G.Phase()), G.K(3)), Be.Own(), Be.Offers(), Ma.End()}, Be.Lost(), Nil{}, ws, Nil{}, v, Me.Bit(Bool.and(True{}, U32.is_ne(g, 0))), e, room, {==}, Unit{}, Be.found(ws, v, g, hc, hg), Wo.bit.yes(Bool.and(True{}, U32.is_ne(g, 0)), Be.not.zero(g, nz)),
    Be.if.no(Ma.Eq(G.V(G.Phase()), G.K(3)), Be.Own(), Be.Offers(), Nil{}, ws, Nil{}, v, 0, e, room, {==}, Unit{}, T.ev.op(Sh.Bin.eq{}, G.V(G.Phase()), G.K(3), Nil{}, ws, Nil{}, v, 1, 3, 0, hp, {==}, {==}), {==},
      T.go.set(G.J(), G.Rec(G.M(G.Last(0)), Ma.Add(G.K(2), G.V(G.Bank()))), Sh.Code.if{ask, G.Deliver.last(), Be.Waits(), Ma.End()}, Nil{}, ws, Nil{}, v, j, e, room, {==}, Unit{},
        No.noted(Nil{}, ws, v, id, G.M(G.Last(0)), Ma.Add(G.K(2), G.V(G.Bank())), U32.add(2, bk), j, No.record(Nil{}, ws, v, two, c, S.Bytes(id), hr, he, l64), T.ev.op(Sh.Bin.add{}, G.K(2), G.V(G.Bank()), Nil{}, ws, Nil{}, v, 2, bk, U32.add(2, bk), {==}, hb, {==}), f, jn),
        Be.if.yes(ask, G.Deliver.last(), Be.Waits(), u1, ws, Nil{}, v, Me.Bit(Bool.or(q1, q2)), e, room, {==}, Unit{},
          T.ev.op(Sh.Bin.or{}, G.Entry.done(Be.Last()), Ma.Eq(G.V(G.J()), G.K(2)), u1, ws, Nil{}, v, Me.Bit(q1), Me.Bit(q2), Me.Bit(Bool.or(q1, q2)), (%bit.of(U32.shrn(rd, c)) : T.Ev(G.Entry.done(Be.Last()), u1, ws, Nil{}, v, _); No.ready(u1, ws, Nil{}, v, c, rd, hc8, hrd, he)), T.ev.op(Sh.Bin.eq{}, G.V(G.J()), G.K(2), u1, ws, Nil{}, v, j, 2, Me.Bit(q2), {==}, {==}, {==}), or.bits(q1, q2)), Wo.bit.yes(Bool.or(q1, q2), w),
          T.go.set(G.T(), G.M(G.Last(0)), Ma.Let(G.KL(), G.Rec(G.V(G.T()), G.K(4)), d1), u1, ws, Nil{}, v, S.Bytes(id), e, room, {==}, Unit{}, No.record(u1, ws, v, two, c, S.Bytes(id), hr, he, l64),
            T.go.set(G.KL(), G.Rec(G.V(G.T()), G.K(4)), d1, u2, ws, Nil{}, v, xl, e, room, {==}, Unit{}, No.noted(u2, ws, v, id, G.V(G.T()), G.K(4), 4, xl, {==}, {==}, f, x4),
              T.go.set(G.KH(), G.Rec(G.V(G.T()), G.K(5)), d2, u3, ws, Nil{}, v, xh, e, room, {==}, Unit{}, No.noted(u3, ws, v, id, G.V(G.T()), G.K(5), 5, xh, {==}, {==}, f, x5), {==})))))))

# after Pop, and after Deliver
def Ps(+a: Nat, +id: Nat, +j: U32, +xl: U32, +xh: U32) -> Le.Sets():
  Con{Le.Known{G.Again(), 1}, Con{Le.Known{G.Ent(), Gr.U(a)}, Ds(id, j, xl, xh)}}

def Es(+a: Nat, +f: Nat, +at: U32, +id: Nat, +j: U32, +xl: U32, +xh: U32) -> Le.Sets():
  Con{Le.Known{G.Taken(), 1}, Con{Le.Known{Ma.Many.var(), 0}, Con{Le.Known{Ma.Next(), U32.add(at, 1)}, Con{Le.Known{G.T2(), Place(f, 0n)}, Ps(a, id, j, xl, xh)}}}}

def Cl(+f: Nat, +xl: U32, +xh: U32, +g: U32, +gh: U32) -> St.Stores():
  [St.Store{0, Place(f, 3n), gh}, St.Store{0, Place(f, 2n), g}, St.Store{0, Place(f, 1n), xh}, St.Store{0, Place(f, 0n), xl}]

def plus(+f: Nat, +i: Nat) -> {U32.add(Place(f, 0n), Gr.U(i)) == Place(f, i) : U32}:
  Gr.eq([f, i], [], Gr.G.a{Gr.G.n{Li.E.d{Li.E.v{0n}}}, Gr.G.n{Li.E.v{1n}}}, Gr.G.n{Li.E.a{Li.E.v{1n}, Li.E.d{Li.E.v{0n}}}}, {==})

def spot(+us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +v: Mm.Buffers, +f: Nat, +i: Nat, h: T.Ev(G.V(G.T2()), us, vs, cs, v, Place(f, 0n))) -> T.Ev(Ma.Add(G.V(G.T2()), G.K(Gr.U(i))), us, vs, cs, v, Place(f, i)):
  %plus(f, i) : T.Ev(Ma.Add(G.V(G.T2()), G.K(Gr.U(i))), us, vs, cs, v, _)
  T.ev.op(Sh.Bin.add{}, G.V(G.T2()), G.K(Gr.U(i)), us, vs, cs, v, Place(f, 0n), Gr.U(i), U32.add(Place(f, 0n), Gr.U(i)), h, {==}, {==})

def deliver.run(+ws: List<&2, U32>, +v: Mm.Buffers, +a: Nat, +f: Nat, +id: Nat, +g: U32, +gh: U32, +j: U32, +xl: U32, +xh: U32, +at: U32, +room: Le.Room(ws), +hf: S.Vars.has(ws, Ma.Fp(), Gr.U(f)), +hg: S.Vars.has(ws, G.GL(), g), +hgh: S.Vars.has(ws, G.GH(), gh), +hat: {Me.Read(v, 1, U32.shrn(g, 2n)) == Some{at} : Maybe<&2, U32>}, +i0: W.In(v, 0, Place(f, 0n)), +i1: W.In(v, 0, Place(f, 1n)), +i2: W.In(v, 0, Place(f, 2n)), +i3: W.In(v, 0, Place(f, 3n))) ->
  J.Runs(G.Deliver(), Le.Puts(Ps(a, id, j, xl, xh), ws), v, Le.Puts(Es(a, f, at, id, j, xl, xh), ws), St.After(Cl(f, xl, xh, g, gh), v)):
  +p = {Ps(a, id, j, xl, xh) : Le.Sets()}
  +q = {Con{Le.Known{G.T2(), Place(f, 0n)}, p} : Le.Sets()}
  +q1 = {Con{Le.Known{Ma.Next(), U32.add(at, 1)}, q} : Le.Sets()}
  +q2 = {Con{Le.Known{Ma.Many.var(), 0}, q1} : Le.Sets()}
  +c1 = {[St.Store{0, Place(f, 0n), xl}] : St.Stores()}
  +c2 = {Con{St.Store{0, Place(f, 1n), xh}, c1} : St.Stores()}
  +c3 = {Con{St.Store{0, Place(f, 2n), g}, c2} : St.Stores()}
  +c4 = {Cl(f, xl, xh, g, gh) : St.Stores()}
  +t1 = {(i0, Unit{}) : St.There(c1, v)}
  +t2 = {(i1, t1) : St.There(c2, v)}
  +t3 = {(i2, t2) : St.There(c3, v)}
  +t4 = {(i3, t3) : St.There(c4, v)}
  +e = {Some{Me.St{Le.Puts(Es(a, f, at, id, j, xl, xh), ws), St.After(c4, v)}} : R.End()}
  +d7 = {Ma.Let(G.Taken(), G.K(1), Ma.End()) : Sh.Code}
  +d6 = {Ma.Let(Ma.Many.var(), G.K(0), d7) : Sh.Code}
  +nx = {Ma.Add(Sh.Exp.at{1, Ma.Shr(G.V(G.GL()), 2)}, G.K(1)) : Sh.Exp}
  +d5 = {Ma.Let(Ma.Next(), nx, d6) : Sh.Code}
  +d4 = {Ma.Put(0, Ma.Add(G.V(G.T2()), G.K(3)), G.V(G.GH()), d5) : Sh.Code}
  +d3 = {Ma.Put(0, Ma.Add(G.V(G.T2()), G.K(2)), G.V(G.GL()), d4) : Sh.Code}
  +d2 = {Ma.Put(0, Ma.Add(G.V(G.T2()), G.K(1)), G.V(G.KH()), d3) : Sh.Code}
  T.go.set(G.T2(), Ma.Shl(G.V(Ma.Fp()), 1), Ma.Put(0, G.V(G.T2()), G.V(G.KL()), d2), p, ws, Nil{}, v, Place(f, 0n), e, room, {==}, Unit{}, (%Fn.left(1n, f) : T.Ev(Ma.Shl(G.V(Ma.Fp()), 1), p, ws, Nil{}, v, _); T.ev.op(Sh.Bin.shl{}, G.V(Ma.Fp()), G.K(1), p, ws, Nil{}, v, Gr.U(f), 1, O.Left(Gr.U(f), 1n), hf, {==}, Wo.shl(Gr.U(f), 1))),
    T.go.put(0, G.V(G.T2()), G.V(G.KL()), d2, q, ws, Nil{}, v, Place(f, 0n), xl, e, room, {==}, Unit{}, {==}, {==}, i0,
      T.go.put(0, Ma.Add(G.V(G.T2()), G.K(1)), G.V(G.KH()), d3, q, ws, c1, v, Place(f, 1n), xh, e, room, {==}, t1, spot(q, ws, c1, v, f, 1n, {==}), {==}, i1,
        T.go.put(0, Ma.Add(G.V(G.T2()), G.K(2)), G.V(G.GL()), d4, q, ws, c2, v, Place(f, 2n), g, e, room, {==}, t2, spot(q, ws, c2, v, f, 2n, {==}), hg, i2,
          T.go.put(0, Ma.Add(G.V(G.T2()), G.K(3)), G.V(G.GH()), d5, q, ws, c3, v, Place(f, 3n), gh, e, room, {==}, t3, spot(q, ws, c3, v, f, 3n, {==}), hgh, i3,
            T.go.set(Ma.Next(), nx, d6, q, ws, c4, v, U32.add(at, 1), e, room, {==}, t4,
              T.ev.op(Sh.Bin.add{}, Sh.Exp.at{1, Ma.Shr(G.V(G.GL()), 2)}, G.K(1), q, ws, c4, v, at, 1, U32.add(at, 1), T.ev.at(1, Ma.Shr(G.V(G.GL()), 2), q, ws, c4, v, U32.shrn(g, 2n), at, T.ev.op(Sh.Bin.shr{}, G.V(G.GL()), G.K(2), q, ws, c4, v, g, 2, U32.shrn(g, 2n), hg, {==}, T.shr(g)), hat), {==}, {==}),
              T.go.set(Ma.Many.var(), G.K(0), d7, q1, ws, c4, v, 0, e, room, {==}, t4, {==},
                T.go.set(G.Taken(), G.K(1), Ma.End(), q2, ws, c4, v, 1, e, room, {==}, t4, {==}, {==}))))))))

# Top.late where Again is 1
def Zs(+a: Nat, +f: Nat, +at: U32, +id: Nat, +j: U32, +xl: U32, +xh: U32) -> Le.Sets():
  Con{Le.Known{G.Again(), 0}, Es(a, f, at, id, j, xl, xh)}

def late.run(+ws: List<&2, U32>, +v: Mm.Buffers, +a: Nat, +f: Nat, +at: U32, +id: Nat, +j: U32, +xl: U32, +xh: U32, +room: Le.Room(ws), +e: R.End(), next: {Me.Code.run(G.Top(), 0, 0, 0, Le.Puts(Zs(a, f, at, id, j, xl, xh), ws), v) == e : R.End()}) -> {Me.Code.run(G.Top.late(), 0, 0, 0, Le.Puts(Es(a, f, at, id, j, xl, xh), ws), v) == e : R.End()}:
  +q = {Es(a, f, at, id, j, xl, xh) : Le.Sets()}
  T.go.yes(G.V(G.Again()), Ma.Let(G.Again(), G.K(0), G.Top()), q, ws, Nil{}, v, 1, e, room, {==}, Unit{}, {==}, {==}, T.go.set(G.Again(), G.K(0), G.Top(), q, ws, Nil{}, v, 0, e, room, {==}, Unit{}, {==}, next))

# The function of the call beside
# -------------------------------

# a word of a record is no word of the header at a
def other.of(q: Bool, +o: Bool, +id: Nat, +m: H.Mem(), +a: Nat, +c: Nat, +e: {Nat.is_eq(Td.Place(o, id), a) == q : Bool}, h: {Nt.Op.size.of(Nt.Cell.frame{}, Nt.Mem.get(Td.Mem(True{}, o, id, m), a)) == Some{Nt.Wd.num{c}} : Maybe<&2, Nt.Wd>}) -> {q == False{} : Bool}:
  match q:
    case False{}:
      {==}
    case True{}:
      K.none.some(Nt.Wd, {True{} == False{} : Bool}, Nt.Wd.num{c}, (%M.get.same(m, Td.Place(o, id), Td.Quiet()) : {Nt.Op.size.of(Nt.Cell.frame{}, _) == Some{Nt.Wd.num{c}} : Maybe<&2, Nt.Wd>}; %Equal.sym(Nat, Td.Place(o, id), a, K.eq.nat(Td.Place(o, id), a, e)) : {Nt.Op.size.of(Nt.Cell.frame{}, Nt.Mem.get(Td.Mem(True{}, o, id, m), _)) == Some{Nt.Wd.num{c}} : Maybe<&2, Nt.Wd>}; h))

def nat.sym(q: Bool, +x: Nat, +y: Nat, +e: {Nat.is_eq(y, x) == q : Bool}, +h: {Nat.is_eq(x, y) == False{} : Bool}) -> {q == False{} : Bool}:
  match q:
    case False{}:
      {==}
    case True{}:
      Equal.trans(Bool, True{}, Nat.is_eq(x, y), False{}, (%K.eq.nat(y, x, e) : {True{} == Nat.is_eq(_, y) : Bool}; Equal.sym(Bool, Nat.is_eq(y, y), True{}, Pd.is.same(y))), h)

def read.keeps(q: Bool, +o: Bool, +id: Nat, +v: Mm.Buffers, +i: U32, +x: U32, +ne: {U32.is_eq(Td.Half(id, Td.Bank(o)), i) == False{} : Bool}, t: St.There(Td.Cs(q, o, id), v), h: {Me.Read(v, 1, i) == Some{x} : Maybe<&2, U32>}) -> {Me.Read(St.After(Td.Cs(q, o, id), v), 1, i) == Some{x} : Maybe<&2, U32>}:
  match q t:
    case True{} t0:
      Equal.trans(Maybe<&2, U32>, Me.Read(St.After(Td.Cs(True{}, o, id), v), 1, i), Me.Read(v, 1, i), Some{x}, St.kept(Td.Cs(True{}, o, id), v, 1, i, t0, (%Equal.sym(Bool, U32.is_eq(Td.Half(id, Td.Bank(o)), i), False{}, ne) : {Bool.and(Bool.not(Bool.and(True{}, _)), True{}) == True{} : Bool}; {==})), h)
    case False{} _:
      h

def frames.header(+m: H.Mem(), +y: S.Lay, +shown: H.Spots(), +w: Nt.Wd, r9: Nc.Beside, +fs: S.Frames(), h: S.Holds(m, y, shown, Re.Frames.tree(Nc.Beside.frames(r9, fs)), w)) -> Fr.Header(m, w):
  match r9 h:
    case Nc.Beside{_, _, _, Fl.Frame{+g, +vs}, _, +js} h0:
      Fr.header(Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+Fl.Val.length(vs), g}}, Gc.Tree.con{Re.Frames.tree(List.append(&2, Fl.Frame, js, fs)), Re.Val.tree(vs, True{})}}, m, y, shown, w, h0)

def apart.of(+n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, +m: H.Mem(), +id: Nat, +ob: Bool, +p: Nat, +wd: Nt.Wd, +g: U32, +gh: U32, +fq: Wa.Fits16(p), +pg: Wa.Pages(v, p), +lo: Td.Long(id, p), +hwo: Lw.Words(m, n, ms, v, 1, 0n), +hi: Lr.Is(n, wd, g, gh), h: Fr.Header(Td.Mem(True{}, ob, id, m), wd)) -> {U32.is_eq(Td.Half(id, Td.Bank(ob)), U32.shrn(g, 2n)) == False{} : Bool}:
  (+a, (+o9, (+c, (+ew, +es)))) = h
  +m1 = {Td.Mem(True{}, ob, id, m) : H.Mem()}
  +t1 = Td.there(True{}, ob, id, v, p, fq, pg, lo)
  +v1 = St.After(Td.Cs(True{}, ob, id), v)
  +w1 = Td.words(True{}, ob, id, m, n, ms, v, p, fq, pg, lo, hwo)
  +pg1 = Td.pages(Td.Cs(True{}, ob, id), v, p, t1, pg)
  +la = {K.le.trans(1n+a, Nv.Wds.length(m1), Nl.P(p), Wa.snd(J.Read.some(v1, 1, U32.add(Ls.At(Nat.add(a, 0n)), 1)), Gc.Le(1n+a, Nv.Wds.length(m1)), Fr.there(m1, a, n, ms, v1, 0n, c, w1, es)), Wa.long(m1, n, ms, v1, p, fq, pg1, w1)) : Gc.Le(1n+a, Nl.P(p))}
  +lb = Wa.before(a, Nl.P(p), la)
  +pl = Td.Place(ob, id)
  +ne = other.of(Nat.is_eq(pl, a), ob, id, m, a, c, {==}, es)
  +f8 = {D0.fits.times2(3n, Nu.n29(), a, N.fits.le(Nu.n29(), a, Nl.P(p), lb, D0.fits.times2(13n, Nu.n16(), p, fq))) : {N.fits(Nu.n32(), Q.times2(3n, a)) == True{} : Bool}}
  +eg = {Equal.trans(U32, U32.shrn(g, 2n), O.Right(g, 2n), Ls.At(a), Equal.sym(U32, O.Right(g, 2n), U32.shrn(g, 2n), T.shr.is(g)), (%Equal.sym(U32, g, Cd.Low8(a), Fr.low(n, a, o9, g, gh, (%ew : Lr.Is(n, _, g, gh); hi))) : {O.Right(_, 2n) == Ls.At(a) : U32}; Rf.low8.right2(a, f8))) : {U32.shrn(g, 2n) == Ls.At(a) : U32}}
  %Equal.sym(U32, U32.shrn(g, 2n), Ls.At(a), eg) : {U32.is_eq(Td.Half(id, Td.Bank(ob)), _) == False{} : Bool}
  Wa.fst({U32.is_eq(Td.Half(id, Td.Bank(ob)), Ls.At(a)) == False{} : Bool}, {U32.is_eq(Td.Half(id, Td.Bank(ob)), U32.add(Ls.At(a), 1)) == False{} : Bool},
    Wa.off.at(Td.Half(id, Td.Bank(ob)), pl, a, Wa.fits31(pl, p, fq, Wa.before(pl, Nl.P(p), Td.reach(ob, id, p, lo))), Wa.fits31(a, p, fq, lb), nat.sym(Nat.is_eq(a, pl), pl, a, {==}, ne), Td.half(ob, id)))

# LEMMA
def header.stays(+q: Bool, +ob: Bool, +id: Nat, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +lane: Nat, +p: Nat, +r9: Nc.Beside, +fs: S.Frames(), +wd: Nt.Wd, +g: U32, +gh: U32, +at: U32, +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(p), +pg: Wa.Pages(v, p), +has: Gc.Spots.has(notes, id, 6n), +lo: Td.Long(id, p),
  +hwo: Lw.Words(m, n, ms, v, 1, 0n), +hi: Lr.Is(n, wd, g, gh), +hho: S.Holds(m, y, shown, Re.Frames.tree(Nc.Beside.frames(r9, fs)), wd), t: St.There(Td.Cs(q, ob, id), v), h: {Me.Read(v, 1, U32.shrn(g, 2n)) == Some{at} : Maybe<&2, U32>}) -> {Me.Read(St.After(Td.Cs(q, ob, id), v), 1, U32.shrn(g, 2n)) == Some{at} : Maybe<&2, U32>}:
  read.keeps(q, ob, id, v, U32.shrn(g, 2n), at, apart.of(n, ms, v, m, id, ob, p, wd, g, gh, fq, pg, lo, hwo, hi, frames.header(Td.Mem(True{}, ob, id, m), y, shown, wd, r9, fs,
    H.keep(m, y, shown, Td.Mem(True{}, ob, id, m), y, shown, Re.Frames.tree(Nc.Beside.frames(r9, fs)), wd, Td.keeps(Tune.layout(), m, shown, notes, ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}, of, fine, Td.Puts(True{}, ob, id), Td.puts.in(True{}, ob, id, notes, Td.in.notes(notes, id, ob, has))), Td.grows(True{}, ob, id, m), hho))), t, h)

# The four words
# --------------

def four.out(+f: Nat, +xl: U32, +xh: U32, +g: U32, +gh: U32, +lo: Nat, +hi: Nat, +fits: Co.Fits(Nat.add(4n, Nat.double(f))), +h0: Gc.Alt(Gc.Le(1n+Nat.add(0n, Nat.double(f)), lo), Gc.Le(hi, Nat.add(0n, Nat.double(f)))), +h1: Gc.Alt(Gc.Le(1n+Nat.add(1n, Nat.double(f)), lo), Gc.Le(hi, Nat.add(1n, Nat.double(f)))), +h2: Gc.Alt(Gc.Le(1n+Nat.add(2n, Nat.double(f)), lo), Gc.Le(hi, Nat.add(2n, Nat.double(f)))), +h3: Gc.Alt(Gc.Le(1n+Nat.add(3n, Nat.double(f)), lo), Gc.Le(hi, Nat.add(3n, Nat.double(f))))) ->
  Co.Out(Cl(f, xl, xh, g, gh), lo, hi):
  +d = Nat.double(f)
  +t = Nat.add(4n, d)
  ((Nat.add(3n, d), ({==}, (N.fits.le(Nu.n32(), Nat.add(3n, d), t, K.le.right(1n, Nat.add(3n, d)), fits), h3))), ((Nat.add(2n, d), ({==}, (N.fits.le(Nu.n32(), Nat.add(2n, d), t, K.le.right(2n, Nat.add(2n, d)), fits), h2))),
    ((Nat.add(1n, d), ({==}, (N.fits.le(Nu.n32(), Nat.add(1n, d), t, K.le.right(3n, Nat.add(1n, d)), fits), h1))), ((Nat.add(0n, d), ({==}, (N.fits.le(Nu.n32(), Nat.add(0n, d), t, K.le.right(4n, d), fits), h0))), Unit{}))))

def four.fits(+two: Nat, +f: Nat, +sm: Sw.Small(two), +h: Gc.Le(Nat.add(4n, Nat.double(f)), Sl.Slice.links(two))) -> Co.Fits(Nat.add(4n, Nat.double(f))):
  N.fits.le(Nu.n32(), Nat.add(4n, Nat.double(f)), Nat.add(128n, Sl.Slice.links(two)), K.le.trans(Nat.add(4n, Nat.double(f)), Sl.Slice.links(two), Nat.add(128n, Sl.Slice.links(two)), h, K.le.right(128n, Sl.Slice.links(two))), Al.small(two, sm))

def up(+i: Nat, +f: Nat, +h: Gc.Le(64n, Nat.double(f))) -> Gc.Le(64n, Nat.add(i, Nat.double(f))):
  K.le.trans(64n, Nat.double(f), Nat.add(i, Nat.double(f)), h, K.le.right(i, Nat.double(f)))

def out.regs(+two: Nat, +f: Nat, +xl: U32, +xh: U32, +g: U32, +gh: U32, +sm: Sw.Small(two), +l: Gc.Le(64n, Nat.double(f)), +h: Gc.Le(Nat.add(4n, Nat.double(f)), Sl.Slice.links(two))) -> Co.Out(Cl(f, xl, xh, g, gh), 0n, 64n):
  four.out(f, xl, xh, g, gh, 0n, 64n, four.fits(two, f, sm, h), Inr{up(0n, f, l)}, Inr{up(1n, f, l)}, Inr{up(2n, f, l)}, Inr{up(3n, f, l)})

def out.links(+two: Nat, +f: Nat, +xl: U32, +xh: U32, +g: U32, +gh: U32, +sm: Sw.Small(two), +h: Gc.Le(Nat.add(4n, Nat.double(f)), Sl.Slice.links(two))) -> Co.Out(Cl(f, xl, xh, g, gh), Sl.Slice.links(two), Nat.add(128n, Sl.Slice.links(two))):
  +l = Sl.Slice.links(two)
  +d = Nat.double(f)
  four.out(f, xl, xh, g, gh, l, Nat.add(128n, l), four.fits(two, f, sm, h), Inl{K.le.trans(1n+d, Nat.add(4n, d), l, K.le.right(3n, 1n+d), h)}, Inl{K.le.trans(2n+d, Nat.add(4n, d), l, K.le.right(2n, 2n+d), h)}, Inl{K.le.trans(3n+d, Nat.add(4n, d), l, K.le.right(1n, 3n+d), h)}, Inl{h})

def ne.place(+f: Nat, +i: Nat, +j: Nat, +h: {U32.is_eq(Gr.U(i), Gr.U(j)) == False{} : Bool}) -> {U32.is_eq(Place(f, i), Place(f, j)) == False{} : Bool}:
  %plus(f, i) : {U32.is_eq(_, Place(f, j)) == False{} : Bool}
  %plus(f, j) : {U32.is_eq(U32.add(Place(f, 0n), Gr.U(i)), _) == False{} : Bool}
  T.far(Place(f, 0n), Gr.U(i), Gr.U(j), h)

# what a list of writes in control says at the place i
def pass(+c: St.Stores(), +v: Mm.Buffers, +j: U32, +i: U32, +x: U32, +z: U32, +ne: {U32.is_eq(j, i) == False{} : Bool}, h: {St.Get(c, v, 0, i) == Some{z} : Maybe<&2, U32>}) -> {St.Get(Con{St.Store{0, j, x}, c}, v, 0, i) == Some{z} : Maybe<&2, U32>}:
  %Equal.sym(Bool, U32.is_eq(j, i), False{}, ne) : {Bool.pick(Maybe<&2, U32>, _, Some{x}, St.Get(c, v, 0, i)) == Some{z} : Maybe<&2, U32>}
  h

def hit(+c: St.Stores(), +v: Mm.Buffers, +i: U32, +x: U32) -> {St.Get(Con{St.Store{0, i, x}, c}, v, 0, i) == Some{x} : Maybe<&2, U32>}:
  %Equal.sym(Bool, U32.is_eq(i, i), True{}, Q.eq.same(i)) : {Bool.pick(Maybe<&2, U32>, _, Some{x}, St.Get(c, v, 0, i)) == Some{x} : Maybe<&2, U32>}
  {==}

def said(+v: Mm.Buffers, +cs: St.Stores(), +i: U32, +x: U32, +t: St.There(cs, v), h: {St.Get(cs, v, 0, i) == Some{x} : Maybe<&2, U32>}) -> S.Control.is(St.After(cs, v), i, x):
  Equal.trans(Maybe<&2, U32>, Me.Read(St.After(cs, v), 0, i), St.Get(cs, v, 0, i), Some{x}, St.get(cs, v, 0, i, t), h)

def four.said(+v: Mm.Buffers, +f: Nat, +xl: U32, +xh: U32, +g: U32, +gh: U32, +t: St.There(Cl(f, xl, xh, g, gh), v)) -> Fours.are(St.After(Cl(f, xl, xh, g, gh), v), f, xl, xh, g, gh):
  +p0 = Place(f, 0n)
  +p1 = Place(f, 1n)
  +p2 = Place(f, 2n)
  +p3 = Place(f, 3n)
  +c1 = {[St.Store{0, p0, xl}] : St.Stores()}
  +c2 = {Con{St.Store{0, p1, xh}, c1} : St.Stores()}
  +c3 = {Con{St.Store{0, p2, g}, c2} : St.Stores()}
  +c4 = {Cl(f, xl, xh, g, gh) : St.Stores()}
  (said(v, c4, p0, xl, t, pass(c3, v, p3, p0, gh, xl, ne.place(f, 3n, 0n, {==}), pass(c2, v, p2, p0, g, xl, ne.place(f, 2n, 0n, {==}), pass(c1, v, p1, p0, xh, xl, ne.place(f, 1n, 0n, {==}), hit(Nil{}, v, p0, xl))))),
    (said(v, c4, p1, xh, t, pass(c3, v, p3, p1, gh, xh, ne.place(f, 3n, 1n, {==}), pass(c2, v, p2, p1, g, xh, ne.place(f, 2n, 1n, {==}), hit(c1, v, p1, xh)))),
      (said(v, c4, p2, g, t, pass(c3, v, p3, p2, gh, g, ne.place(f, 3n, 2n, {==}), hit(c2, v, p2, g))), said(v, c4, p3, gh, t, hit(c3, v, p3, gh)))))

def four.keep(+v: Mm.Buffers, +u: Mm.Buffers, +e: Wa.Same0(v, u), +f: Nat, +a: U32, +b: U32, +c: U32, +d: U32, h: Fours.are(v, f, a, b, c, d)) -> Fours.are(u, f, a, b, c, d):
  (h0, (h1, (h2, h3))) = h
  (Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, Place(f, 0n)), Me.Read(v, 0, Place(f, 0n)), Some{a}, Wa.read0(v, u, e, Place(f, 0n)), h0), (Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, Place(f, 1n)), Me.Read(v, 0, Place(f, 1n)), Some{b}, Wa.read0(v, u, e, Place(f, 1n)), h1),
    (Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, Place(f, 2n)), Me.Read(v, 0, Place(f, 2n)), Some{c}, Wa.read0(v, u, e, Place(f, 2n)), h2), Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, Place(f, 3n)), Me.Read(v, 0, Place(f, 3n)), Some{d}, Wa.read0(v, u, e, Place(f, 3n)), h3))))

# the own work stays
def own.at(o: Maybe<&2, S.Own>, +cs: St.Stores(), +v: Mm.Buffers, +two: Nat, +sm: Sw.Small(two), +t: St.There(cs, v), +u: Co.Out(cs, Sl.Slice.links(two), Nat.add(128n, Sl.Slice.links(two))), h: S.Own.at(o, v, two)) -> S.Own.at(o, St.After(cs, v), two):
  match o h:
    case None{} _:
      Unit{}
    case Some{S.Own{+id, _, _}} Tuple{a, Tuple{b, c}}:
      +l = Sl.Slice.links(two)
      (Co.link(cs, v, two, 64n, l, Nat.add(128n, l), S.Bytes(id), t, u, Al.small(two, sm), K.le.add(l, 64n), Li.le([l], [], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.k{64n}}}, Li.E.a{Li.E.k{128n}, Li.E.v{0n}}, Unit{}, {==}), a),
        (Co.link(cs, v, two, 65n, l, Nat.add(128n, l), 3, t, u, Al.small(two, sm), K.le.add(l, 65n), Li.le([l], [], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.k{65n}}}, Li.E.a{Li.E.k{128n}, Li.E.v{0n}}, Unit{}, {==}), b),
          Co.link(cs, v, two, 102n, l, Nat.add(128n, l), S.Bytes(id), t, u, Al.small(two, sm), K.le.add(l, 102n), Li.le([l], [], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.k{102n}}}, Li.E.a{Li.E.k{128n}, Li.E.v{0n}}, Unit{}, {==}), c)))

def keep.le(+l: Nat, +x: Nat, +y: Nat, +h: Gc.Le(x, y)) -> Gc.Le(Nat.add(l, x), Nat.add(l, y)):
  Li.le([l, x, y], [Li.Two{Li.E.v{1n}, Li.E.v{2n}}], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, (h, Unit{}), {==})

def links.few(+l: Nat, +a: Nat, +ha8: Gc.Le(1n+a, 8n)) -> Gc.Le(Nat.add(l, Nat.add(64n, Nat.double(a))), Nat.add(l, 78n)):
  keep.le(l, Nat.add(64n, Nat.double(a)), 78n, Al.last.few(a, ha8))

# Top, and the end
# ----------------

def close(+own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +id: Nat, +o: S.Offer, +r9: Nc.Beside, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +ws: List<&2, U32>, +ob: Bool, +j: U32, +f: Nat, +xl: U32, +xh: U32, +at: U32, +g: U32, +gh: U32, +q: Bool, +rw: Le.Room(ws), +t1: St.There(Td.Cs(q, ob, id), v), +t2: St.There(Cl(f, xl, xh, g, gh), St.After(Td.Cs(q, ob, id), v)), +nd: Pd.Named(q, ob, id, List.append(&2, S.Entry, as, [No.Given(id, o, fs)])),
  +t5: St.There(At.Cs(Le.Puts(Zs(J.Offered(own, as), f, at, id, j, xl, xh), ws), b, J.Count(own, as, Nil{})), St.After(Cl(f, xl, xh, g, gh), St.After(Td.Cs(q, ob, id), v))), +run0: {Me.Code.run(G.Beside(), 0, 0, 0, vs, v) == Some{Me.St{Le.Puts(Es(J.Offered(own, as), f, at, id, j, xl, xh), ws), St.After(Cl(f, xl, xh, g, gh), St.After(Td.Cs(q, ob, id), v))}} : R.End()}, +sz: J.Sets(vs, ws, List.append(&2, U32, Be.Start.vars(), Be.Walk.sets())),
  h: At.Tops(own, as, Nil{}, Le.Puts(Zs(J.Offered(own, as), f, at, id, j, xl, xh), ws), St.After(Cl(f, xl, xh, g, gh), St.After(Td.Cs(q, ob, id), v)), n, ms, two, Td.Mem(q, ob, id, m), shown, notes, ss, start, lim, b, old, r, y)) -> Got(own, List.append(&2, S.Entry, as, [No.Given(id, o, fs)]), as, f, xl, xh, g, gh, at, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, Td.Bank(ob)):
  (+us, (+top, (+ok, (+so, (+tr, +now))))) = h
  +c = J.Count(own, as, Nil{})
  +a = J.Offered(own, as)
  +X = {Zs(a, f, at, id, j, xl, xh) : Le.Sets()}
  +zs = {Le.Puts(X, ws) : List<&2, U32>}
  +ys = {Le.Puts(Es(a, f, at, id, j, xl, xh), ws) : List<&2, U32>}
  +rz = Le.room.puts(X, ws, rw)
  +c1 = {Td.Cs(q, ob, id) : St.Stores()}
  +v1 = St.After(c1, v)
  +cl = {Cl(f, xl, xh, g, gh) : St.Stores()}
  +v2 = St.After(cl, v1)
  +m1 = {Td.Mem(q, ob, id, m) : H.Mem()}
  +ct = {At.Cs(zs, b, c) : St.Stores()}
  +u = St.After(ct, v2)
  +xs = {Le.Puts(us, zs) : List<&2, U32>}
  +es = {List.append(&2, S.Entry, as, [No.Given(id, o, fs)]) : List<&2, S.Entry>}
  +sa = {Gc.Spot{Nat.sub(Nl.Spot(b, 0n), 1n), 960n} : Gc.Spot}
  +js = {List.append(&2, U32, Be.Start.vars(), Be.Walk.sets()) : List<&2, U32>}
  +ns = {[G.Again(), G.Taken(), Ma.Many.var(), Ma.Next(), G.T2(), G.Again(), G.Ent(), G.KH(), G.KL(), G.T(), G.J()] : List<&2, U32>}
  (xs, (u, (At.Mem(zs, m1, b, c), (
    Equal.trans(R.End(), Me.Code.run(G.Seq(G.Beside(), G.Top.late()), 0, 0, 0, vs, v), Me.Code.run(G.Top.late(), 0, 0, 0, ys, v2), Some{Me.St{xs, u}}, Le.seq(G.Beside(), G.Top.late(), 0, vs, v, ys, v2, run0), late.run(ws, v2, a, f, at, id, j, xl, xh, rw, Some{Me.St{xs, u}}, top)),
    (tr, (now, ((At.stays(us, zs, G.Taken(), 1, rz, ok, so, {==}, Le.knows(X, ws, G.Taken(), 1, rw, {==}, {==})), (At.stays(us, zs, Ma.Next(), U32.add(at, 1), rz, ok, so, {==}, Le.knows(X, ws, Ma.Next(), U32.add(at, 1), rw, {==}, {==})), At.stays(us, zs, Ma.Many.var(), 0, rz, ok, so, {==}, Le.knows(X, ws, Ma.Many.var(), 0, rw, {==}, {==})))),
      (four.keep(v2, u, Wa.same0(ct, v2, t5, {==}), f, xl, xh, g, gh, four.said(v1, f, xl, xh, g, gh, t2)),
        (A.wrote.trans(m, m1, At.Mem(zs, m1, b, c), Con{sa, J.Told.spots(es)}, Pd.told.wrote(q, ob, id, m, sa, es, nd), At.wrote(m1, zs, b, c, J.Told.spots(es))),
          (Be.sets.wide(vs, xs, List.append(&2, U32, js, List.append(&2, U32, ns, J.Top.vars())), Gets.vars(), {==}, T.sets.then(vs, ws, xs, js, List.append(&2, U32, ns, J.Top.vars()), sz, T.sets.then(ws, zs, xs, ns, J.Top.vars(), (X, ({==}, ({==}, {==}))), (us, ({==}, (ok, so)))))),
            T.writes.then(v, v1, u, Nil{}, J.Dropped(es, Td.Bank(ob)), Four(f), J.Top.words(S.Space{start, lim, Nat.add(960n, b), old, r, y}), (c1, ({==}, (t1, Pd.told.writes(q, ob, id, es, nd)))),
              T.writes.then(v1, v2, u, Four(f), Nil{}, Nil{}, J.Top.words(S.Space{start, lim, Nat.add(960n, b), old, r, y}), (cl, ({==}, (t2, (Inl{({==}, Inr{Inr{Inr{Inl{{==}}}}})}, (Inl{({==}, Inr{Inr{Inl{{==}}}})}, (Inl{({==}, Inr{Inl{{==}}})}, (Inl{({==}, Inl{{==}})}, Unit{}))))))), At.writes(v2, zs, b, c, t5)))))))))))))

# the split of what is left
def split.left(+own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +k: Nat, +ek: {k == 1n+J.Offered(own, as) : Nat}, h: Pd.Splits(own, as, k)) -> J.Split(own, as, J.Count(own, as, Nil{})):
  match h:
    case Inl{+sp}:
      Al.too.many(J.Split(own, as, J.Count(own, as, Nil{})), J.Offered(own, as), (%ek : Gc.Le(_, J.Offered(own, as)); At.split.le(own, as, k, sp)))
    case Inr{Tuple{_, sp}}:
      %Equal.sym(Nat, J.Count(own, as, Nil{}), J.Offered(own, as), K.add.zero(J.Offered(own, as))) : J.Split(own, as, _)
      sp

def topped(+own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +id: Nat, +o: S.Offer, +r9: Nc.Beside, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +ws: List<&2, U32>, +ob: Bool, +j: U32, +f: Nat, +xl: U32, +xh: U32, +at: U32, +g: U32, +gh: U32, +q: Bool, +lane: Nat, +p: Nat, +k: Nat, +x0: Nat,
  +rw: Le.Room(ws), +sm: Sw.Small(two), +ha8: Gc.Le(1n+J.Offered(own, as), 8n), +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(p), +pg: Wa.Pages(v, p), +le: Nl.Long(b, p), +hb: Gc.Le(64n, b),
  +hr: S.Vars.has(ws, G.Rel(), Gr.U(Sl.Slice.links(two))), +ho: S.Vars.has(ws, G.On(), 1), +hf: S.Vars.has(ws, G.Fc(), Gr.U(k)), +hj: S.Vars.has(ws, G.Join(), 0), +ek: {k == 1n+J.Offered(own, as) : Nat}, +sp: J.Split(own, as, J.Count(own, as, Nil{})),
  +hown: S.Own.at(own, v, two), +hoff: S.Offers.at(List.append(&2, S.Entry, as, [No.Given(id, o, fs)]), v, two, Pd.At64(S.Own.count(own))), +hwa: S.Watched.at(Nl.Watched(own, List.append(&2, S.Entry, as, [No.Given(id, o, fs)]), Nil{}), m, y, shown, Nl.Spot(b, 0n)), +hsp: S.Space.at(n, v, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +hwo: Lw.Words(m, n, ms, v, 1, 0n),
  +e0: {Nt.Mem.get(m, b) == Nt.Wd.num{J.Count(own, List.append(&2, S.Entry, as, [No.Given(id, o, fs)]), Nil{})} : Nt.Wd}, +f0: {Nt.Mem.get(m, Td2.Late(b)) == Nt.Wd.num{x0} : Nt.Wd}, +wh: Pd.Where(q, id, notes, p), +nd: Pd.Named(q, ob, id, List.append(&2, S.Entry, as, [No.Given(id, o, fs)])), +fp: Frame.place(two, f, v),
  +run0: {Me.Code.run(G.Beside(), 0, 0, 0, vs, v) == Some{Me.St{Le.Puts(Es(J.Offered(own, as), f, at, id, j, xl, xh), ws), St.After(Cl(f, xl, xh, g, gh), St.After(Td.Cs(q, ob, id), v))}} : R.End()}, +sz: J.Sets(vs, ws, List.append(&2, U32, Be.Start.vars(), Be.Walk.sets())), fw: At.Fewer(J.Offered(own, as), J.Count(own, as, Nil{}), T.D(Le.Puts(Zs(J.Offered(own, as), f, at, id, j, xl, xh), ws), G.Ripe()))) -> Got(own, List.append(&2, S.Entry, as, [No.Given(id, o, fs)]), as, f, xl, xh, g, gh, at, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, Td.Bank(ob)):
  ((+f1, +f2), (+i0, (+i1, (+i2, +i3)))) = fp
  (+x2, (+rx, +ri)) = fw
  +e = No.Given(id, o, fs)
  +a = J.Offered(own, as)
  +c = J.Count(own, as, Nil{})
  +ci = {K.add.zero(a) : {c == a : Nat}}
  +l = Sl.Slice.links(two)
  +X = {Zs(a, f, at, id, j, xl, xh) : Le.Sets()}
  +zs = {Le.Puts(X, ws) : List<&2, U32>}
  +rz = Le.room.puts(X, ws, rw)
  +c1 = {Td.Cs(q, ob, id) : St.Stores()}
  +t1 = {Pd.there(q, ob, id, v, p, notes, fq, pg, wh) : St.There(c1, v)}
  +v1 = St.After(c1, v)
  +m1 = {Td.Mem(q, ob, id, m) : H.Mem()}
  +cl = {Cl(f, xl, xh, g, gh) : St.Stores()}
  +t2 = {(St.after.in(c1, v, 0, Place(f, 3n), t1, i3), (St.after.in(c1, v, 0, Place(f, 2n), t1, i2), (St.after.in(c1, v, 0, Place(f, 1n), t1, i1), (St.after.in(c1, v, 0, Place(f, 0n), t1, i0), Unit{})))) : St.There(cl, v1)}
  +v2 = St.After(cl, v1)
  +e1 = Wa.same0(c1, v, t1, Pd.none0(q, ob, id))
  +e2 = Co.same1(cl, v1, t2, {==})
  +pg1 = Td.pages(c1, v, p, t1, pg)
  +pg2 = Td.pages(cl, v1, p, t2, pg1)
  +ol = out.links(two, f, xl, xh, g, gh, sm, f2)
  +hsp2 = Co.space(cl, v1, n, S.Space{start, lim, Nat.add(960n, b), old, r, y}, t2, out.regs(two, f, xl, xh, g, gh, sm, f1, f2), Wa.space0(n, v, v1, e1, S.Space{start, lim, Nat.add(960n, b), old, r, y}, hsp))
  +hown2 = own.at(own, cl, v1, two, sm, t2, ol, Wa.own0(own, v, v1, e1, two, hown))
  +ofa = Wa.fst(S.Offers.at(as, v, two, Pd.At64(S.Own.count(own))), S.Link.is(v, two, Pd.At64(a), S.Bytes(id)), Pd.last.offer(as, e, v, two, S.Own.count(own), hoff))
  +hoff2 = Co.offers(as, cl, v1, two, S.Own.count(own), l, Nat.add(128n, l), t2, ol, Al.small(two, sm), K.le.add(l, Nat.add(64n, Nat.double(S.Own.count(own)))),
    K.le.trans(Nat.add(l, Nat.add(64n, Nat.double(a))), Nat.add(l, 78n), Nat.add(128n, l), links.few(l, a, ha8), Li.le([l], [], Li.E.a{Li.E.v{0n}, Li.E.k{78n}}, Li.E.a{Li.E.k{128n}, Li.E.v{0n}}, Unit{}, {==})), Wa.offers0(as, v, v1, e1, two, Pd.At64(S.Own.count(own)), ofa))
  +h25 = {(%Equal.sym(Nat, c, a, ci) : Gc.Le(1n+_, 25n); K.le.trans(1n+a, 8n, 25n, ha8, {==})) : Gc.Le(1n+c, 25n)}
  +hwa2 = Pd.watched(q, ob, id, Nl.Watched(own, as, Nil{}), m, shown, notes, ss, lane, start, lim, b, old, r, y, p, of, fine, wh, (%Equal.sym(Nat, List.length(&2, S.Frames(), Nl.Watched(own, as, Nil{})), c, Nl.watched.len(own, as, Nil{})) : Gc.Le(1n+_, 960n); K.le.trans(1n+c, 25n, 960n, h25, {==})),
    Pd.fewer(Nl.Watched(own, as, Nil{}), S.Entry.watch(e), m, y, shown, Nl.Spot(b, 0n), (%Pd.watched.snoc(own, as, e) : S.Watched.at(_, m, y, shown, Nl.Spot(b, 0n)); hwa)))
  +hwo2 = Co.cells(m1, v1, v2, e2, n, ms, Pd.words(q, ob, id, m, n, ms, v, p, notes, fq, pg, wh, hwo))
  +e01 = Equal.trans(Nt.Wd, Nt.Mem.get(m1, b), Nt.Mem.get(m, b), Nt.Wd.num{J.Count(own, List.append(&2, S.Entry, as, [No.Given(id, o, fs)]), Nil{})}, Pd.same(q, ob, id, m, shown, notes, ss, lane, start, lim, b, old, r, y, p, of, fine, wh, 0n, {==}), e0)
  +f01 = Equal.trans(Nt.Wd, Nt.Mem.get(m1, Td2.Late(b)), Nt.Mem.get(m, Td2.Late(b)), Nt.Wd.num{x0}, Pd.same(q, ob, id, m, shown, notes, ss, lane, start, lim, b, old, r, y, p, of, fine, wh, 959n, {==}), f0)
  +he1 = {(%Equal.sym(Nat, c, a, ci) : S.Vars.has(zs, G.Ent(), Gr.U(_)); Le.knows(X, ws, G.Ent(), Gr.U(a), rw, {==}, {==})) : S.Vars.has(zs, G.Ent(), Gr.U(c))}
  +hr1 = {Le.knows(X, ws, G.Rel(), Gr.U(l), rw, {==}, hr) : S.Vars.has(zs, G.Rel(), Gr.U(l))}
  +lo = {K.le.add(a, 0n) : Gc.Le(a, c)}
  +gk = {(%Equal.sym(Nat, c, a, ci) : {k == 1n+_ : Nat}; ek) : {k == 1n+c : Nat}}
  close(own, as, id, o, r9, fs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, ws, ob, j, f, xl, xh, at, g, gh, q, rw, t1, t2, nd, At.slots(v2, zs, b, c, p, fq, pg2, le), run0, sz,
    At.tops.of(own, as, Nil{}, zs, v2, n, ms, two, m1, shown, notes, ss, start, lim, b, old, r, y, lane, p, J.Count(own, List.append(&2, S.Entry, as, [No.Given(id, o, fs)]), Nil{}), x0, c, x2, rz, h25, fine, of, fq, pg2, le, hb, hr1, Le.knows(X, ws, G.On(), 1, rw, {==}, ho), he1, Le.knows(X, ws, G.Join(), 0, rw, {==}, hj), sp, rx, ri, hown2, hoff2, hwa2, hsp2, hwo2, e01, f01,
      At.top(c, k, c, zs, v2, n, two, start, lim, b, old, r, y, p, rz, h25, Inr{(gk, {==})}, fq, pg2, le, he1, Le.knows(X, ws, G.Fc(), Gr.U(k), rw, {==}, hf), hr1, hsp2, At.ends(c, own, as, c, v2, two, At.split.le(own, as, c, sp), lo, hown2, hoff2))))

# From the state
# --------------

def opened(+own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +id: Nat, +o: S.Offer, +r9: Nc.Beside, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +l: U32, +h: U32, +g: U32, +gh: U32, +ob: Bool, +j: U32, +rd: U32, +f: Nat, +xl: U32, +xh: U32, +at: U32, +lane: Nat, +p: Nat, +x0: Nat, +x1: Nat, +k: Nat, +ws: List<&2, U32>, +w: U32, +z: U32, +wd: Nt.Wd,
  +room: Le.Room(vs), +sm: Sw.Small(two), +rm: J.Room(own, List.append(&2, S.Entry, as, [No.Given(id, o, fs)]), Nil{}), +hl: S.Vars.has(vs, G.KL(), l), +hh: S.Vars.has(vs, G.KH(), h), +hbk: S.Vars.has(vs, G.Bank(), Td.Bank(ob)), +hfp: S.Vars.has(vs, Ma.Fp(), Gr.U(f)), +fp: Frame.place(two, f, v), +kp: J.Kept(List.append(&2, S.Entry, as, [No.Given(id, o, fs)]), notes, v), +jn: S.Note.is(v, id, U32.add(2, Td.Bank(ob)), j), +hrd: S.Vars.has(vs, G.Ready(), rd), +wt: Here(j, rd, J.Offered(own, as)), +x4: S.Note.is(v, id, 4, xl), +x5: S.Note.is(v, id, 5, xh), +hat: {Me.Read(v, 1, U32.shrn(g, 2n)) == Some{at} : Maybe<&2, U32>},
  +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(p), +pg: Wa.Pages(v, p), +le: Nl.Long(b, p), +hb: Gc.Le(64n, b),
  +e0: {Nt.Mem.get(m, b) == Nt.Wd.num{J.Count(own, List.append(&2, S.Entry, as, [No.Given(id, o, fs)]), Nil{})} : Nt.Wd}, +f0: {Nt.Mem.get(m, Td2.Late(b)) == Nt.Wd.num{x0} : Nt.Wd},
  +hr: S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +ho: S.Vars.has(vs, G.On(), 1), +he: S.Vars.has(vs, G.Ent(), Gr.U(J.Count(own, List.append(&2, S.Entry, as, [No.Given(id, o, fs)]), Nil{}))), +sp: J.Split(own, List.append(&2, S.Entry, as, [No.Given(id, o, fs)]), k), +hf: S.Vars.has(vs, G.Fc(), Gr.U(k)), +hx: S.Vars.has(vs, G.Ripe(), Gr.U(x1)), +ris: J.Ripe.is(J.Offered(own, List.append(&2, S.Entry, as, [No.Given(id, o, fs)])), J.Count(own, List.append(&2, S.Entry, as, [No.Given(id, o, fs)]), Nil{}), x1),
  +la: J.Last(J.Count(own, List.append(&2, S.Entry, as, [No.Given(id, o, fs)]), Nil{}), k, vs, v, two, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +hown: S.Own.at(own, v, two), +hoff: S.Offers.at(List.append(&2, S.Entry, as, [No.Given(id, o, fs)]), v, two, Pd.At64(S.Own.count(own))), +hwa: S.Watched.at(Nl.Watched(own, List.append(&2, S.Entry, as, [No.Given(id, o, fs)]), Nil{}), m, y, shown, Nl.Spot(b, 0n)), +hsp: S.Space.at(n, v, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +hwo: Lw.Words(m, n, ms, v, 1, 0n),
  +hi: Lr.Is(n, wd, g, gh), +hho: S.Holds(m, y, shown, Re.Frames.tree(Nc.Beside.frames(r9, fs)), wd),
  +hw: {Me.Read(v, 1, Ls.At(Nl.Spot(b, J.Offered(own, as)))) == Some{w} : Maybe<&2, U32>}, +hz: {Me.Read(v, 1, U32.add(U32.shrn(w, 2n), 2)) == Some{z} : Maybe<&2, U32>}, +walk: J.Runs(Be.Falls(4n), J.Walk.vars(vs, l, h, z), v, ws, v), +hc: S.Vars.has(ws, G.Came(), 1), +hg: S.Vars.has(ws, G.GL(), g), +hgh: S.Vars.has(ws, G.GH(), gh), +nz: {U32.is_eq(g, 0) == False{} : Bool}, +st: J.Sets(J.Walk.vars(vs, l, h, z), ws, Be.Walk.sets())) ->
  Got(own, List.append(&2, S.Entry, as, [No.Given(id, o, fs)]), as, f, xl, xh, g, gh, at, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, Td.Bank(ob)):
  (_, (+i0, (+i1, (+i2, +i3)))) = fp
  +a = J.Offered(own, as)
  +c = J.Count(own, as, Nil{})
  +e = No.Given(id, o, fs)
  +es = {List.append(&2, S.Entry, as, [No.Given(id, o, fs)]) : List<&2, S.Entry>}
  +ea = Pd.offered.snoc(own, as, e)
  +ec = {Equal.trans(Nat, J.Count(own, es, Nil{}), J.Offered(own, es), 1n+a, K.add.zero(J.Offered(own, es)), ea) : {J.Count(own, es, Nil{}) == 1n+a : Nat}}
  +ek = No.split.given(own, as, id, o, fs, k, sp)
  +l65 = No.phase.at(as, id, o, fs, v, two, S.Own.count(own), hoff)
  +hph = No.phase.of(J.Count(own, es, Nil{}), a, k, vs, v, two, S.Space{start, lim, Nat.add(960n, b), old, r, y}, ec, ek, l65, la)
  +he1 = {(%ec : S.Vars.has(vs, G.Ent(), Gr.U(_)); he) : S.Vars.has(vs, G.Ent(), Gr.U(1n+a))}
  +xs = {J.Walk.vars(vs, l, h, z) : List<&2, U32>}
  +rw = Be.room.sets(xs, ws, Be.Walk.sets(), Le.room.puts(Be.Us7(l, h, z), vs, room), st)
  +ko = Pd.kept.last(as, e, notes, v, kp)
  +has = Wa.fst(Gc.Spots.has(notes, id, S.Record.words()), J.Reaches(v, 5n+id), ko)
  +lg = Pd.reach(v, id, p, fq, pg, Wa.snd(Gc.Spots.has(notes, id, S.Record.words()), J.Reaches(v, 5n+id), ko))
  +fi = Pd.fits(id, p, fq, lg)
  +l64 = {Wa.snd(S.Offers.at(as, v, two, Pd.At64(S.Own.count(own))), S.Link.is(v, two, Pd.At64(a), S.Bytes(id)), Pd.last.offer(as, e, v, two, S.Own.count(own), hoff)) : S.Link.is(v, two, Pd.At64(a), S.Bytes(id))}
  +ha8 = {(%ea : Gc.Le(_, 8n); Wa.snd(Gc.Le(J.Count(own, es, Nil{}), 24n), Gc.Le(J.Offered(own, es), 8n), rm)) : Gc.Le(1n+a, 8n)}
  +hr2 = Be.kept(vs, ws, l, h, z, G.Rel(), Gr.U(Sl.Slice.links(two)), room, ({==}, {==}), st, hr)
  +he2 = Be.kept(vs, ws, l, h, z, G.Ent(), Gr.U(1n+a), room, ({==}, {==}), st, he1)
  +hp2 = Be.kept(vs, ws, l, h, z, G.Phase(), 1, room, ({==}, {==}), st, hph)
  +hb2 = Be.kept(vs, ws, l, h, z, G.Bank(), Td.Bank(ob), room, ({==}, {==}), st, hbk)
  +Y = {Ds(id, j, xl, xh) : Le.Sets()}
  +ys = {Le.Puts(Y, ws) : List<&2, U32>}
  +ry = Le.room.puts(Y, ws, rw)
  +q = Pd.Tells(ys, a, id, 1)
  +wh = {Pd.stands(q, id, notes, p, (has, lg)) : Pd.Where(q, id, notes, p)}
  +nd = {Pd.named(q, ob, id, es, (Pd.dropped.last(as, id, o, S.Phase.given{}, fs, Td.Bank(ob)), Pd.told.last(as, id, o, S.Phase.given{}, fs, ob))) : Pd.Named(q, ob, id, es)}
  +c1 = {Td.Cs(q, ob, id) : St.Stores()}
  +t1 = {Pd.there(q, ob, id, v, p, notes, fq, pg, wh) : St.There(c1, v)}
  +v1 = St.After(c1, v)
  +he3 = {Le.knows(Y, ws, G.Ent(), Gr.U(1n+a), rw, {==}, he2) : S.Vars.has(ys, G.Ent(), Gr.U(1n+a))}
  +pop = {Pl.told.run(q, ob, id, ys, v, a, 1, Le.knows(Y, ws, G.Phase(), 1, rw, {==}, hp2), {==}, he3, Pd.drop.run(q, ob, id, ys, v, two, a, 1, ry, he3, Le.knows(Y, ws, G.Rel(), Gr.U(Sl.Slice.links(two)), rw, {==}, hr2), Le.knows(Y, ws, G.Bank(), Td.Bank(ob), rw, {==}, hb2), l64, l65, {==}, T.place(id, fi), t1)) :
    {Me.Code.run(G.Pop(), 0, 0, 0, ys, v) == Some{Me.St{Le.Puts(Ps(a, id, j, xl, xh), ws), v1}} : R.End()}}
  +end = {Some{Me.St{Le.Puts(Es(a, f, at, id, j, xl, xh), ws), St.After(Cl(f, xl, xh, g, gh), v1)}} : R.End()}
  +hat1 = header.stays(q, ob, id, v, n, ms, m, shown, notes, ss, start, lim, b, old, r, y, lane, p, r9, fs, wd, g, gh, at, fine, of, fq, pg, has, lg, hwo, hi, hho, t1, hat)
  +dl = deliver.run(ws, v1, a, f, id, g, gh, j, xl, xh, at, rw, Be.kept(vs, ws, l, h, z, Ma.Fp(), Gr.U(f), room, ({==}, {==}), st, hfp), hg, hgh, hat1, St.after.in(c1, v, 0, Place(f, 0n), t1, i0), St.after.in(c1, v, 0, Place(f, 1n), t1, i1), St.after.in(c1, v, 0, Place(f, 2n), t1, i2), St.after.in(c1, v, 0, Place(f, 3n), t1, i3))
  +run0 = {Be.head(vs, v, ws, b, a, p, l, h, w, z, end, room, fq, le, Nl.base(n, v, start, lim, b, old, r, y, hsp), he1, hl, hh, hw, hz, walk,
    Equal.trans(R.End(), Me.Code.run(Be.Rest(), 0, 0, 0, ws, v), Me.Code.run(G.Seq(G.Pop(), G.Deliver()), 0, 0, 0, ys, v), end, first.run(ws, v, two, a, id, g, Td.Bank(ob), j, rd, xl, xh, rw, ha8, hr2, he2, hc, hg, hp2, hb2, Be.kept(vs, ws, l, h, z, G.Ready(), rd, room, ({==}, {==}), st, hrd), nz, l64, fi, jn, wt, x4, x5),
      Equal.trans(R.End(), Me.Code.run(G.Seq(G.Pop(), G.Deliver()), 0, 0, 0, ys, v), Me.Code.run(G.Deliver(), 0, 0, 0, Le.Puts(Ps(a, id, j, xl, xh), ws), v1), end, Le.seq(G.Pop(), G.Deliver(), 0, ys, v, Le.Puts(Ps(a, id, j, xl, xh), ws), v1, pop), dl))) : {Me.Code.run(G.Beside(), 0, 0, 0, vs, v) == end : R.End()}}
  +X = {Zs(a, f, at, id, j, xl, xh) : Le.Sets()}
  +zs = {Le.Puts(X, ws) : List<&2, U32>}
  +ci = {K.add.zero(a) : {c == a : Nat}}
  +h25 = {(%Equal.sym(Nat, c, a, ci) : Gc.Le(1n+_, 25n); K.le.trans(1n+a, 8n, 25n, ha8, {==})) : Gc.Le(1n+c, 25n)}
  +rs = {(%Equal.sym(Nat, c, a, ci) : J.Ripe.is(1n+_, 1n+_, x1); %ea : J.Ripe.is(_, 1n+a, x1); %ec : J.Ripe.is(J.Offered(own, es), _, x1); ris) : J.Ripe.is(1n+c, 1n+c, x1)}
  +fw = {(%K.add.zero(a) : At.Fewer(_, c, T.D(zs, G.Ripe())); At.ripe.offer(c, x1, T.D(zs, G.Ripe()), h25, At.held.is(zs, G.Ripe(), Gr.U(x1), Le.knows(X, ws, G.Ripe(), Gr.U(x1), rw, {==}, Be.kept(vs, ws, l, h, z, G.Ripe(), Gr.U(x1), room, ({==}, {==}), st, hx))), rs)) : At.Fewer(a, c, T.D(zs, G.Ripe()))}
  topped(own, as, id, o, r9, fs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, ws, ob, j, f, xl, xh, at, g, gh, q, lane, p, k, x0, rw, sm, ha8, fine, of, fq, pg, le, hb, hr2, Be.kept(vs, ws, l, h, z, G.On(), 1, room, ({==}, {==}), st, ho), Be.kept(vs, ws, l, h, z, G.Fc(), Gr.U(k), room, ({==}, {==}), st, hf), Be.left(vs, ws, l, h, z, room, st), ek, split.left(own, as, k, ek, Pd.splits(own, as, e, k, sp)), hown, hoff, hwa, hsp, hwo, e0, f0, wh, nd, fp, run0,
    T.sets.then(vs, xs, ws, Be.Start.vars(), Be.Walk.sets(), Be.begun(vs, l, h, z), st), fw)

# for any place of the lane
def Goal(+own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +id: Nat, +o: S.Offer, +r9: Nc.Beside, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +l: U32, +h: U32, +g: U32, +gh: U32, +ob: Bool, +j: U32, +rd: U32, +f: Nat, +xl: U32, +xh: U32, +at: U32, +lane: Nat, +base: Nat) -> Type:
  J.Stands(lane, S.Cells{m, shown, notes, ss}, S.Space{start, lim, base, old, r, y}, v) -> J.Tracks(own, List.append(&2, S.Entry, as, [No.Given(id, o, fs)]), Nil{}, False{}, True{}, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, base, old, r, y}) -> Nw.Room.now(m, S.Space{start, lim, base, old, r, y}, J.Count(own, List.append(&2, S.Entry, as, [No.Given(id, o, fs)]), Nil{})) -> J.Walks(vs, v, S.Space{start, lim, base, old, r, y}, J.Offered(own, as), l, h, g, gh) -> J.Beside.frame(n, S.Cells{m, shown, notes, ss}, S.Space{start, lim, base, old, r, y}, r9, fs, g, gh) -> Got(own, List.append(&2, S.Entry, as, [No.Given(id, o, fs)]), as, f, xl, xh, g, gh, at, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, base, old, r, y}, Td.Bank(ob))

def stood(+own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +id: Nat, +o: S.Offer, +r9: Nc.Beside, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +l: U32, +h: U32, +g: U32, +gh: U32, +ob: Bool, +j: U32, +rd: U32, +f: Nat, +xl: U32, +xh: U32, +at: U32, +lane: Nat,
  +room: Le.Room(vs), +sm: Sw.Small(two), +rm: J.Room(own, List.append(&2, S.Entry, as, [No.Given(id, o, fs)]), Nil{}), +hl: S.Vars.has(vs, G.KL(), l), +hh: S.Vars.has(vs, G.KH(), h), +hbk: S.Vars.has(vs, G.Bank(), Td.Bank(ob)), +hfp: S.Vars.has(vs, Ma.Fp(), Gr.U(f)), +fp: Frame.place(two, f, v), +kp: J.Kept(List.append(&2, S.Entry, as, [No.Given(id, o, fs)]), notes, v), +jn: S.Note.is(v, id, U32.add(2, Td.Bank(ob)), j), +hrd: S.Vars.has(vs, G.Ready(), rd), +wt: Here(j, rd, J.Offered(own, as)), +x4: S.Note.is(v, id, 4, xl), +x5: S.Note.is(v, id, 5, xh), +hat: {Me.Read(v, 1, U32.shrn(g, 2n)) == Some{at} : Maybe<&2, U32>}, +hb: Gc.Le(64n, b), st: J.Stands(lane, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, v), tr: J.Tracks(own, List.append(&2, S.Entry, as, [No.Given(id, o, fs)]), Nil{}, False{}, True{}, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}), nu: At.Counts(m, b, J.Count(own, List.append(&2, S.Entry, as, [No.Given(id, o, fs)]), Nil{})), wk: J.Walks(vs, v, S.Space{start, lim, Nat.add(960n, b), old, r, y}, J.Offered(own, as), l, h, g, gh), bf: J.Beside.frame(n, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, r9, fs, g, gh)) -> Got(own, List.append(&2, S.Entry, as, [No.Given(id, o, fs)]), as, f, xl, xh, g, gh, at, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, Td.Bank(ob)):
  (+fine, (+of, (+p, (+fq, (+pg, +le))))) = st
  (+k, ((+hr, (+ho, (+he, ((+sp, (+hf, (+x1, (+hx, +ris)))), _)))), (+la, (+hown, (+hoff, (+hwa, (+hsp, +hwo))))))) = tr
  (+e0, (+x0, (+f0, _))) = nu
  (+w, (+z, (+hw, (+hz, (+ws, (+walk, (+hc, (+hg, (+hgh, (+nz, +se)))))))))) = wk
  (+wd, (+hi, +hho)) = bf
  opened(own, as, id, o, r9, fs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, l, h, g, gh, ob, j, rd, f, xl, xh, at, lane, p, x0, x1, k, ws, w, z, wd, room, sm, rm, hl, hh, hbk, hfp, fp, kp, jn, hrd, wt, x4, x5, hat, fine, of, fq, pg, le, hb, e0, f0, hr, ho, he, sp, hf, hx, ris, la, hown, hoff, hwa, hsp, hwo, hi, hho, hw, hz, walk, hc, hg, hgh, nz, se)

def from(+own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +id: Nat, +o: S.Offer, +r9: Nc.Beside, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +l: U32, +h: U32, +g: U32, +gh: U32, +ob: Bool, +j: U32, +rd: U32, +f: Nat, +xl: U32, +xh: U32, +at: U32, +lane: Nat,
  +room: Le.Room(vs), +sm: Sw.Small(two), +rm: J.Room(own, List.append(&2, S.Entry, as, [No.Given(id, o, fs)]), Nil{}), +hl: S.Vars.has(vs, G.KL(), l), +hh: S.Vars.has(vs, G.KH(), h), +hbk: S.Vars.has(vs, G.Bank(), Td.Bank(ob)), +hfp: S.Vars.has(vs, Ma.Fp(), Gr.U(f)), +fp: Frame.place(two, f, v), +kp: J.Kept(List.append(&2, S.Entry, as, [No.Given(id, o, fs)]), notes, v), +jn: S.Note.is(v, id, U32.add(2, Td.Bank(ob)), j), +hrd: S.Vars.has(vs, G.Ready(), rd), +wt: Here(j, rd, J.Offered(own, as)), +x4: S.Note.is(v, id, 4, xl), +x5: S.Note.is(v, id, 5, xh), +hat: {Me.Read(v, 1, U32.shrn(g, 2n)) == Some{at} : Maybe<&2, U32>}) -> Goal(own, as, id, o, r9, fs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, old, r, y, l, h, g, gh, ob, j, rd, f, xl, xh, at, lane, Nat.add(960n, b)):
  +st => tr => nu => wk => bf => stood(own, as, id, o, r9, fs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, l, h, g, gh, ob, j, rd, f, xl, xh, at, lane, room, sm, rm, hl, hh, hbk, hfp, fp, kp, jn, hrd, wt, x4, x5, hat, Nl.start.of(lane, m, shown, notes, ss, start, lim, Nat.add(960n, b), old, r, y, v, st), st, tr, At.counts(m, start, lim, b, old, r, y, J.Count(own, List.append(&2, S.Entry, as, [No.Given(id, o, fs)]), Nil{}), nu), wk, bf)

def moved(+own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +id: Nat, +o: S.Offer, +r9: Nc.Beside, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +l: U32, +h: U32, +g: U32, +gh: U32, +ob: Bool, +j: U32, +rd: U32, +f: Nat, +xl: U32, +xh: U32, +at: U32, +lane: Nat,
  +room: Le.Room(vs), +sm: Sw.Small(two), +rm: J.Room(own, List.append(&2, S.Entry, as, [No.Given(id, o, fs)]), Nil{}), +hl: S.Vars.has(vs, G.KL(), l), +hh: S.Vars.has(vs, G.KH(), h), +hbk: S.Vars.has(vs, G.Bank(), Td.Bank(ob)), +hfp: S.Vars.has(vs, Ma.Fp(), Gr.U(f)), +fp: Frame.place(two, f, v), +kp: J.Kept(List.append(&2, S.Entry, as, [No.Given(id, o, fs)]), notes, v), +jn: S.Note.is(v, id, U32.add(2, Td.Bank(ob)), j), +hrd: S.Vars.has(vs, G.Ready(), rd), +wt: Here(j, rd, J.Offered(own, as)), +x4: S.Note.is(v, id, 4, xl), +x5: S.Note.is(v, id, 5, xh), +hat: {Me.Read(v, 1, U32.shrn(g, 2n)) == Some{at} : Maybe<&2, U32>}, +base: Nat, le: Gc.Le(960n, base)) -> Goal(own, as, id, o, r9, fs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, old, r, y, l, h, g, gh, ob, j, rd, f, xl, xh, at, lane, base):
  %K.le.sub(960n, base, le) : Goal(own, as, id, o, r9, fs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, old, r, y, l, h, g, gh, ob, j, rd, f, xl, xh, at, lane, _)
  from(own, as, id, o, r9, fs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, Nat.sub(base, 960n), old, r, y, l, h, g, gh, ob, j, rd, f, xl, xh, at, lane, room, sm, rm, hl, hh, hbk, hfp, fp, kp, jn, hrd, wt, x4, x5, hat)

def Any(+own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +id: Nat, +o: S.Offer, +r9: Nc.Beside, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +l: U32, +h: U32, +g: U32, +gh: U32, +ob: Bool, +j: U32, +rd: U32, +f: Nat, +xl: U32, +xh: U32, +at: U32, +lane: Nat, +es: List<&2, S.Entry>, +b: U32) -> Type:
  J.Room(own, es, Nil{}) -> J.Stands(lane, cs, s, v) -> J.Tracks(own, es, Nil{}, False{}, True{}, vs, v, n, ms, two, cs, s) -> Nw.Room.now(S.Cells.mem(cs), s, J.Count(own, es, Nil{})) -> J.Walks(vs, v, s, J.Offered(own, as), l, h, g, gh) -> J.Beside.frame(n, cs, s, r9, fs, g, gh) -> J.Kept.in(es, cs, v) -> S.Vars.has(vs, G.Bank(), b) -> S.Note.is(v, id, U32.add(2, b), j) -> Got(own, es, as, f, xl, xh, g, gh, at, vs, v, n, ms, two, cs, s, b)

def all(+own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +id: Nat, +o: S.Offer, +r9: Nc.Beside, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, cs: S.Cells, s: S.Space, +l: U32, +h: U32, +g: U32, +gh: U32, +ob: Bool, +j: U32, +rd: U32, +f: Nat, +xl: U32, +xh: U32, +at: U32, +lane: Nat,
  +room: Le.Room(vs), +sm: Sw.Small(two), +hl: S.Vars.has(vs, G.KL(), l), +hh: S.Vars.has(vs, G.KH(), h), +hfp: S.Vars.has(vs, Ma.Fp(), Gr.U(f)), +fp: Frame.place(two, f, v), +hrd: S.Vars.has(vs, G.Ready(), rd), +wt: Here(j, rd, J.Offered(own, as)), +x4: S.Note.is(v, id, 4, xl), +x5: S.Note.is(v, id, 5, xh), +hat: {Me.Read(v, 1, U32.shrn(g, 2n)) == Some{at} : Maybe<&2, U32>}) -> Any(own, as, id, o, r9, fs, vs, v, n, ms, two, cs, s, l, h, g, gh, ob, j, rd, f, xl, xh, at, lane, List.append(&2, S.Entry, as, [No.Given(id, o, fs)]), Td.Bank(ob)):
  match cs s:
    case S.Cells{+m, +shown, +notes, +ss} S.Space{+start, +lim, +base, +old, +r, +y}:
      +rm => +st => tr => nu => wk => bf => +kp => +hbk => +jn =>
        moved(own, as, id, o, r9, fs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, old, r, y, l, h, g, gh, ob, j, rd, f, xl, xh, at, lane, room, sm, rm, hl, hh, hbk, hfp, fp, kp, jn, hrd, wt, x4, x5, hat, base, K.le.trans(960n, U32.to_nat(1024), base, {==}, Nl.start.of(lane, m, shown, notes, ss, start, lim, base, old, r, y, v, st)))(st)(tr)(nu)(wk)(bf)

def bank(+b: U32, e: Gc.Alt({b == 0 : U32}, {b == 1 : U32}), +own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +id: Nat, +o: S.Offer, +r9: Nc.Beside, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +l: U32, +h: U32, +g: U32, +gh: U32, +j: U32, +rd: U32, +f: Nat, +xl: U32, +xh: U32, +at: U32, +lane: Nat,
  +room: Le.Room(vs), +sm: Sw.Small(two), +hl: S.Vars.has(vs, G.KL(), l), +hh: S.Vars.has(vs, G.KH(), h), +hfp: S.Vars.has(vs, Ma.Fp(), Gr.U(f)), +fp: Frame.place(two, f, v), +hrd: S.Vars.has(vs, G.Ready(), rd), +wt: Here(j, rd, J.Offered(own, as)), +x4: S.Note.is(v, id, 4, xl), +x5: S.Note.is(v, id, 5, xh), +hat: {Me.Read(v, 1, U32.shrn(g, 2n)) == Some{at} : Maybe<&2, U32>}) -> Any(own, as, id, o, r9, fs, vs, v, n, ms, two, cs, s, l, h, g, gh, True{}, j, rd, f, xl, xh, at, lane, List.append(&2, S.Entry, as, [No.Given(id, o, fs)]), b):
  match e:
    case Inl{+q}:
      %Equal.sym(U32, b, 0, q) : Any(own, as, id, o, r9, fs, vs, v, n, ms, two, cs, s, l, h, g, gh, True{}, j, rd, f, xl, xh, at, lane, List.append(&2, S.Entry, as, [No.Given(id, o, fs)]), _)
      all(own, as, id, o, r9, fs, vs, v, n, ms, two, cs, s, l, h, g, gh, True{}, j, rd, f, xl, xh, at, lane, room, sm, hl, hh, hfp, fp, hrd, wt, x4, x5, hat)
    case Inr{+q}:
      %Equal.sym(U32, b, 1, q) : Any(own, as, id, o, r9, fs, vs, v, n, ms, two, cs, s, l, h, g, gh, True{}, j, rd, f, xl, xh, at, lane, List.append(&2, S.Entry, as, [No.Given(id, o, fs)]), _)
      all(own, as, id, o, r9, fs, vs, v, n, ms, two, cs, s, l, h, g, gh, False{}, j, rd, f, xl, xh, at, lane, room, sm, hl, hh, hfp, fp, hrd, wt, x4, x5, hat)

def by.list(+es: List<&2, S.Entry>, +b: U32, e: Gc.Alt({b == 0 : U32}, {b == 1 : U32}), +own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +id: Nat, +o: S.Offer, +r9: Nc.Beside, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +l: U32, +h: U32, +g: U32, +gh: U32, +j: U32, +rd: U32, +f: Nat, +xl: U32, +xh: U32, +at: U32, +lane: Nat,
  +room: Le.Room(vs), +sm: Sw.Small(two), +hl: S.Vars.has(vs, G.KL(), l), +hh: S.Vars.has(vs, G.KH(), h), +hfp: S.Vars.has(vs, Ma.Fp(), Gr.U(f)), +fp: Frame.place(two, f, v), +hrd: S.Vars.has(vs, G.Ready(), rd), +wt: Here(j, rd, J.Offered(own, as)), +x4: S.Note.is(v, id, 4, xl), +x5: S.Note.is(v, id, 5, xh), +hat: {Me.Read(v, 1, U32.shrn(g, 2n)) == Some{at} : Maybe<&2, U32>}, +q: J.Last.given(es, as, id, o, fs)) -> Any(own, as, id, o, r9, fs, vs, v, n, ms, two, cs, s, l, h, g, gh, True{}, j, rd, f, xl, xh, at, lane, es, b):
  %Equal.sym(List<&2, S.Entry>, es, List.append(&2, S.Entry, as, [No.Given(id, o, fs)]), q) : Any(own, as, id, o, r9, fs, vs, v, n, ms, two, cs, s, l, h, g, gh, True{}, j, rd, f, xl, xh, at, lane, _, b)
  bank(b, e, own, as, id, o, r9, fs, vs, v, n, ms, two, cs, s, l, h, g, gh, j, rd, f, xl, xh, at, lane, room, sm, hl, hh, hfp, fp, hrd, wt, x4, x5, hat)

# LEMMA
def gets.law() -> Gets.law():
  +lane => +own => +es => +as => +id => +o => +r9 => +fs => +vs => +v => +n => +ms => +two => +cs => +s => +l => +h => +g => +gh => +b => +j => +rd => +f => +xl => +xh => +at => +q => +long => +sm => rm => st => tr => nu => +hl => +hh => hbk => e => +hfp => +fp => kp => wk => bf => jn => +hrd => +wt => +x4 => +x5 => +hat =>
    by.list(es, b, e, own, as, id, o, r9, fs, vs, v, n, ms, two, cs, s, l, h, g, gh, j, rd, f, xl, xh, at, lane, T.room(vs, long), sm, hl, hh, hfp, fp, hrd, wt, x4, x5, hat, q)(rm)(st)(tr)(nu)(wk)(bf)(kp)(hbk)(jn)
