# The first lane parks its place: the turn
# ========================================
#
# Beside of ../../Machine/group.bend, behind its walk down the frames, when another lane has the call and all that Parks asks holds (`alone.run` of ./lanes_beside_alone.bend is the other side of this question). LEMMA run: it writes the
# frame of the call beside at the last entry, and then it is Park. ph: the phase of the last entry; any one but 3, which is the lane's own work.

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
import ./lanes_beside_alone.bend as Al

# the variables then: the address of the frame of the last entry, and what the record says
def Us(+p: U32, +j: U32) -> Le.Sets():
  [Le.Known{G.U0(), p}, Le.Known{G.J(), j}]

# LEMMA
def run(+ws: List<&2, U32>, +v: Mm.Buffers, +two: Nat, +b: Nat, +a: Nat, +q: Nat, +id: Nat, +g: U32, +gh: U32, +bk: U32, +j: U32, +rd: U32, +solo: U32, +turns: U32, +wish: U32, +flat: U32, +hp: U32, +to: U32, +li: U32, +room: Le.Room(ws), +fq: Wa.Fits16(q), +le: Nl.Long(b, q), +ha8: Gc.Le(1n+a, 8n),
  +bs: {Me.Read(v, 0, G.Reg.base()) == Some{Cd.Low8(Nat.add(960n, b))} : Maybe<&2, U32>}, +hr: S.Vars.has(ws, G.Rel(), Gr.U(Sl.Slice.links(two))), +he: S.Vars.has(ws, G.Ent(), Gr.U(1n+a)), +hc: S.Vars.has(ws, G.Came(), 1), +hg: S.Vars.has(ws, G.GL(), g), +hgh: S.Vars.has(ws, G.GH(), gh), +ph: U32, +nh: {U32.is_eq(ph, 3) == False{} : Bool}, +hph: S.Vars.has(ws, G.Phase(), ph), +hbk: S.Vars.has(ws, G.Bank(), bk),
  +hrd: S.Vars.has(ws, G.Ready(), rd), +hme: S.Vars.has(ws, G.Me(), 0), +has: S.Vars.has(ws, G.Aside(), 0), +htw: S.Vars.has(ws, Ma.Two(), Gr.U(two)), +hle: S.Vars.has(ws, Ma.Left(), turns), +hwi: S.Vars.has(ws, G.Wish(), wish), +hfl: S.Vars.has(ws, G.Flat(), flat), +nz: {U32.is_eq(g, 0) == False{} : Bool}, +l64: S.Link.is(v, two, Pd.At64(a), S.Bytes(id)),
  +f: {N.fits(Nu.n32(), Nat.mul(8n, id)) == True{} : Bool}, +jn: S.Note.is(v, id, U32.add(2, bk), j), +n2: {U32.is_eq(j, 2) == False{} : Bool}, +n3: {U32.is_eq(j, 3) == False{} : Bool}, +w: J.Beside.Waits(rd, a), +c1: S.Link.is(v, two, G.At.solo(), solo), +c2: S.Control.is(v, 16, hp), +c3: S.Control.is(v, 18, to), +c4: S.Control.is(v, G.Reg.lim(), li),
  +pk: {J.Beside.Parks(solo, turns, wish, flat, hp, to, li, Gr.U(two)) == True{} : Bool}, t2: St.There(Nr.Cs2(g, gh, Ls.At(Nl.Spot(b, a))), v)) ->
  {Me.Code.run(Be.Rest(), 0, 0, 0, ws, v) == Me.Code.run(G.Park(), 0, 0, 0, Le.Puts(Us(Ls.At(Nl.Spot(b, a)), j), ws), St.After(Nr.Cs2(g, gh, Ls.At(Nl.Spot(b, a))), v)) : R.End()}:
  (+i2, (+i1, _)) = t2
  +p = Ls.At(Nl.Spot(b, a))
  +rl = Gr.U(Sl.Slice.links(two))
  +s1 = {[St.Store{1, p, g}] : St.Stores()}
  +s2 = {Nr.Cs2(g, gh, p) : St.Stores()}
  +u1 = {[Le.Known{G.J(), j}] : Le.Sets()}
  +u2 = {Con{Le.Known{G.U0(), p}, u1} : Le.Sets()}
  +e = Me.Code.run(G.Park(), 0, 0, 0, Le.Puts(u2, ws), St.After(s2, v))
  +t0 = {(i2, (i1, Unit{})) : St.There(s2, v)}
  +ask = {Ma.Join(G.Entry.done(Be.Last()), Ma.Eq(G.V(G.J()), G.K(2))) : Sh.Exp}
  +d2 = {Ma.Put(1, Ma.Add(G.V(G.U0()), G.K(1)), G.V(G.GH()), Be.Stays()) : Sh.Code}
  Be.if.yes(Be.Found(), Sh.Code.if{Ma.Eq(G.V(G.Phase()), G.K(3)), Be.Own(), Be.Offers(), Ma.End()}, Be.Lost(), Nil{}, ws, Nil{}, v, Me.Bit(Bool.and(True{}, U32.is_ne(g, 0))), e, room, {==}, Unit{}, Be.found(ws, v, g, hc, hg), Wo.bit.yes(Bool.and(True{}, U32.is_ne(g, 0)), Be.not.zero(g, nz)),
    Be.if.no(Ma.Eq(G.V(G.Phase()), G.K(3)), Be.Own(), Be.Offers(), Nil{}, ws, Nil{}, v, 0, e, room, {==}, Unit{}, T.ev.op(Sh.Bin.eq{}, G.V(G.Phase()), G.K(3), Nil{}, ws, Nil{}, v, ph, 3, 0, hph, {==}, Al.eq.no(ph, 3, nh)), {==},
      T.go.set(G.J(), G.Rec(G.M(G.Last(0)), Ma.Add(G.K(2), G.V(G.Bank()))), Sh.Code.if{ask, G.Deliver.last(), Be.Waits(), Ma.End()}, Nil{}, ws, Nil{}, v, j, e, room, {==}, Unit{},
        No.noted(Nil{}, ws, v, id, G.M(G.Last(0)), Ma.Add(G.K(2), G.V(G.Bank())), U32.add(2, bk), j, No.record(Nil{}, ws, v, two, a, S.Bytes(id), hr, he, l64), T.ev.op(Sh.Bin.add{}, G.K(2), G.V(G.Bank()), Nil{}, ws, Nil{}, v, 2, bk, U32.add(2, bk), {==}, hbk, {==}), f, jn),
        Be.if.no(ask, G.Deliver.last(), Be.Waits(), u1, ws, Nil{}, v, 0, e, room, {==}, Unit{},
          T.ev.op(Sh.Bin.or{}, G.Entry.done(Be.Last()), Ma.Eq(G.V(G.J()), G.K(2)), u1, ws, Nil{}, v, 0, 0, 0, (%w : T.Ev(G.Entry.done(Be.Last()), u1, ws, Nil{}, v, _); No.ready(u1, ws, Nil{}, v, a, rd, ha8, hrd, he)), T.ev.op(Sh.Bin.eq{}, G.V(G.J()), G.K(2), u1, ws, Nil{}, v, j, 2, 0, {==}, {==}, Al.eq.no(j, 2, n2)), {==}), {==},
          Be.if.no(Ma.Eq(G.V(G.J()), G.K(3)), G.Pop(), Sh.Code.if{G.Lent(), G.Leave(), G.Root.put(Be.Last(), G.V(G.GL()), G.V(G.GH()), Be.Stays()), Ma.End()}, u1, ws, Nil{}, v, 0, e, room, {==}, Unit{}, T.ev.op(Sh.Bin.eq{}, G.V(G.J()), G.K(3), u1, ws, Nil{}, v, j, 3, 0, {==}, {==}, Al.eq.no(j, 3, n3)), {==},
            Be.if.no(G.Lent(), G.Leave(), G.Root.put(Be.Last(), G.V(G.GL()), G.V(G.GH()), Be.Stays()), u1, ws, Nil{}, v, 0, e, room, {==}, Unit{}, T.ev.op(Sh.Bin.or{}, G.V(G.Me()), G.V(G.Aside()), u1, ws, Nil{}, v, 0, 0, 0, hme, has, {==}), {==},
              T.go.set(G.U0(), G.Root(Be.Last()), Ma.Put(1, G.V(G.U0()), G.V(G.GL()), d2), u1, ws, Nil{}, v, p, e, room, {==}, Unit{}, Be.place(u1, ws, Nil{}, v, b, a, q, fq, le, bs, he),
                T.go.put(1, G.V(G.U0()), G.V(G.GL()), d2, u2, ws, Nil{}, v, p, g, e, room, {==}, Unit{}, {==}, hg, i1,
                  T.go.put(1, Ma.Add(G.V(G.U0()), G.K(1)), G.V(G.GH()), Be.Stays(), u2, ws, s1, v, U32.add(p, 1), gh, e, room, {==}, (i1, Unit{}), {==}, hgh, i2,
                    Be.if.yes(Be.Asks(), G.Park(), Be.Alone(), u2, ws, s2, v, Me.Bit(J.Beside.Parks(solo, turns, wish, flat, hp, to, li, Gr.U(two))), e, room, {==}, t0, Al.asks(u2, ws, s2, v, rl, solo, turns, wish, flat, hp, to, li, Gr.U(two), hr, c1, hle, hwi, hfl, c2, c3, c4, htw), Wo.bit.yes(J.Beside.Parks(solo, turns, wish, flat, hp, to, li, Gr.U(two)), pk), {==}))))))))))
