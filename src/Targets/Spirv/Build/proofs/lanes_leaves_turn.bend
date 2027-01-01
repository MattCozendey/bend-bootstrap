# A lane that works for an offer leaves it: the turn
# ==================================================
#
# Beside of ../../Machine/group.bend, behind its walk down the frames, when another lane has the call and this lane works for an offer (Lent): as `run` of ./lanes_park_turn.bend, for a lane that is not at its own place. LEMMA run: nothing is
# written, and then it is Leave. ph: the phase of the last entry; any one but 3, which is the lane's own work. me, as: the number of the lane, and whether its place is parked.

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

# LEMMA
def run(+ws: List<&2, U32>, +v: Mm.Buffers, +two: Nat, +a: Nat, +id: Nat, +g: U32, +bk: U32, +j: U32, +rd: U32, +me: U32, +as: U32, +room: Le.Room(ws), +ha8: Gc.Le(1n+a, 8n),
  +hr: S.Vars.has(ws, G.Rel(), Gr.U(Sl.Slice.links(two))), +he: S.Vars.has(ws, G.Ent(), Gr.U(1n+a)), +hc: S.Vars.has(ws, G.Came(), 1), +hg: S.Vars.has(ws, G.GL(), g), +ph: U32, +nh: {U32.is_eq(ph, 3) == False{} : Bool}, +hph: S.Vars.has(ws, G.Phase(), ph), +hbk: S.Vars.has(ws, G.Bank(), bk),
  +hrd: S.Vars.has(ws, G.Ready(), rd), +hme: S.Vars.has(ws, G.Me(), me), +has: S.Vars.has(ws, G.Aside(), as), +ne: {U32.is_ne(U32.or(me, as), 0) == True{} : Bool}, +nz: {U32.is_eq(g, 0) == False{} : Bool}, +l64: S.Link.is(v, two, Pd.At64(a), S.Bytes(id)),
  +f: {N.fits(Nu.n32(), Nat.mul(8n, id)) == True{} : Bool}, +jn: S.Note.is(v, id, U32.add(2, bk), j), +n2: {U32.is_eq(j, 2) == False{} : Bool}, +n3: {U32.is_eq(j, 3) == False{} : Bool}, +w: J.Beside.Waits(rd, a)) ->
  {Me.Code.run(Be.Rest(), 0, 0, 0, ws, v) == Me.Code.run(G.Leave(), 0, 0, 0, Le.Puts([Le.Known{G.J(), j}], ws), v) : R.End()}:
  +u1 = {[Le.Known{G.J(), j}] : Le.Sets()}
  +e = Me.Code.run(G.Leave(), 0, 0, 0, Le.Puts(u1, ws), v)
  +ask = {Ma.Join(G.Entry.done(Be.Last()), Ma.Eq(G.V(G.J()), G.K(2))) : Sh.Exp}
  Be.if.yes(Be.Found(), Sh.Code.if{Ma.Eq(G.V(G.Phase()), G.K(3)), Be.Own(), Be.Offers(), Ma.End()}, Be.Lost(), Nil{}, ws, Nil{}, v, Me.Bit(Bool.and(True{}, U32.is_ne(g, 0))), e, room, {==}, Unit{}, Be.found(ws, v, g, hc, hg), Wo.bit.yes(Bool.and(True{}, U32.is_ne(g, 0)), Be.not.zero(g, nz)),
    Be.if.no(Ma.Eq(G.V(G.Phase()), G.K(3)), Be.Own(), Be.Offers(), Nil{}, ws, Nil{}, v, 0, e, room, {==}, Unit{}, T.ev.op(Sh.Bin.eq{}, G.V(G.Phase()), G.K(3), Nil{}, ws, Nil{}, v, ph, 3, 0, hph, {==}, Al.eq.no(ph, 3, nh)), {==},
      T.go.set(G.J(), G.Rec(G.M(G.Last(0)), Ma.Add(G.K(2), G.V(G.Bank()))), Sh.Code.if{ask, G.Deliver.last(), Be.Waits(), Ma.End()}, Nil{}, ws, Nil{}, v, j, e, room, {==}, Unit{},
        No.noted(Nil{}, ws, v, id, G.M(G.Last(0)), Ma.Add(G.K(2), G.V(G.Bank())), U32.add(2, bk), j, No.record(Nil{}, ws, v, two, a, S.Bytes(id), hr, he, l64), T.ev.op(Sh.Bin.add{}, G.K(2), G.V(G.Bank()), Nil{}, ws, Nil{}, v, 2, bk, U32.add(2, bk), {==}, hbk, {==}), f, jn),
        Be.if.no(ask, G.Deliver.last(), Be.Waits(), u1, ws, Nil{}, v, 0, e, room, {==}, Unit{},
          T.ev.op(Sh.Bin.or{}, G.Entry.done(Be.Last()), Ma.Eq(G.V(G.J()), G.K(2)), u1, ws, Nil{}, v, 0, 0, 0, (%w : T.Ev(G.Entry.done(Be.Last()), u1, ws, Nil{}, v, _); No.ready(u1, ws, Nil{}, v, a, rd, ha8, hrd, he)), T.ev.op(Sh.Bin.eq{}, G.V(G.J()), G.K(2), u1, ws, Nil{}, v, j, 2, 0, {==}, {==}, Al.eq.no(j, 2, n2)), {==}), {==},
          Be.if.no(Ma.Eq(G.V(G.J()), G.K(3)), G.Pop(), Sh.Code.if{G.Lent(), G.Leave(), G.Root.put(Be.Last(), G.V(G.GL()), G.V(G.GH()), Be.Stays()), Ma.End()}, u1, ws, Nil{}, v, 0, e, room, {==}, Unit{}, T.ev.op(Sh.Bin.eq{}, G.V(G.J()), G.K(3), u1, ws, Nil{}, v, j, 3, 0, {==}, {==}, Al.eq.no(j, 3, n3)), {==},
            Be.if.yes(G.Lent(), G.Leave(), G.Root.put(Be.Last(), G.V(G.GL()), G.V(G.GH()), Be.Stays()), u1, ws, Nil{}, v, U32.or(me, as), e, room, {==}, Unit{}, T.ev.op(Sh.Bin.or{}, G.V(G.Me()), G.V(G.Aside()), u1, ws, Nil{}, v, me, as, U32.or(me, as), hme, has, {==}), ne, {==}))))))
