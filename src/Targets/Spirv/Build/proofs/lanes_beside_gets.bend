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
