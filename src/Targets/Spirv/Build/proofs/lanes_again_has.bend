# What a lane that works again has in its variables, and that it is what its slice says
# ====================================================================================
#
# After the pass (Some.passes of ./lanes_back_found.bend) the variables are as the slice v says, but for the word of the results: no entry is new, and nothing waits to be offered. So the save of ./lanes_back_save.bend takes them. LEMMAS has, rests, ent,
# ready.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_boots_host.bend as Bh
import ./lanes_kept_back.bend as Kb
import ./lanes_kept_same.bend as Ks
import ./lanes_known_on.bend as Ko
import ./lanes_lane.bend as La
import ./lanes_left_ways_join.bend as Lw
import ./lanes_links.bend as Ln
import ./lanes_now.bend as N
import ./lanes_on_view.bend as V
import ./lanes_ready_moved.bend as Mv
import ./lanes_ready_save.bend as Sv
import ./lanes_rest.bend as Re
import ./lanes_rest_word.bend as Pv
import ./lanes_rests_first.bend as F
import ./lanes_rests_regs.bend as Rr
import ./lanes_rests_save.bend as Ss
import ./lanes_rests_slot.bend as Mw
import ./lanes_saves_on.bend as So
import ./lanes_state.bend as S
import ./lanes_steps.bend as T
import ./lanes_takes_on.bend as Tk
import ./lanes_waits_vars.bend as Wv
import ../../Machine/proofs/top_text.bend as To
import ./lanes_back_pass.bend as Bp
import ./lanes_waits_save.bend as Ws

def Xs() -> Data:
  List<&2, U32>

def Vars(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +j: Nat, +rd: U32, +v: Mm.Buffers, +vs: Xs(), +ys: Xs()) -> Data:
  Bp.Vars(Bp.Stay(1n+k, two, tn, b, p, 1n+j, Tk.Val(v, two, 21), vs), 1n+j, Gr.U(1n+j), Tk.Val(v, two, 45), rd, ys)

# Top cuts nothing
# ----------------

def pick.same(z: Bool, +x: U32) -> {Me.Pick(Me.Bit(z), x, x) == x : U32}:
  match z:
    case True{}:
      {==}
    case False{}:
      {==}

def less.all(+n: Nat) -> {To.Less(n, Gr.U(n)) == Gr.U(n) : U32}:
  %Equal.sym(U32, U32.from_nat(n), Gr.U(n), Nm.u32.from(n)) : {Me.Pick(Me.Bit(U32.is_lt(_, Gr.U(n))), _, Gr.U(n)) == Gr.U(n) : U32}
  pick.same(U32.is_lt(Gr.U(n), Gr.U(n)), Gr.U(n))

def less.none(+n: Nat, +x: U32, +h: {U32.is_lt(Gr.U(n), x) == False{} : Bool}) -> {To.Less(n, x) == x : U32}:
  %Equal.sym(U32, U32.from_nat(n), Gr.U(n), Nm.u32.from(n)) : {Me.Pick(Me.Bit(U32.is_lt(_, x)), _, x) == x : U32}
  %Equal.sym(Bool, U32.is_lt(Gr.U(n), x), False{}, h) : {Me.Pick(Me.Bit(_), Gr.U(n), x) == x : U32}
  {==}

# nothing waits to be offered
def over(+k: Nat, +two: Nat, +j: Nat, +u: Mm.Buffers, +v: Mm.Buffers, +sm: Sw.Small(two), +vw: S.View.of(u, 1n+k, two, v), +a44: S.Link.is(v, two, 44, Gr.U(1n+j)), +be: Lw.Below(two, v)) -> {U32.is_lt(Gr.U(1n+j), Tk.Val(v, two, 45)) == False{} : Bool}:
  Ws.below(two, v, Gr.U(1n+j), Tk.Val(v, two, 45), a44, Tk.val(u, two, 1n+k, v, 45n, {==}, sm, vw), be)

def fc(+j: Nat, +ys: Xs(), +h: Bt.Vars.has(ys, G.Fc(), To.Less(1n+j, Gr.U(1n+j)))) -> Bt.Vars.has(ys, G.Fc(), Gr.U(1n+j)):
  %less.all(1n+j) : Bt.Vars.has(ys, G.Fc(), _)
  h

def rp(+j: Nat, +x: U32, +ys: Xs(), +no: {U32.is_lt(Gr.U(1n+j), x) == False{} : Bool}, +h: Bt.Vars.has(ys, G.Ripe(), To.Less(1n+j, x))) -> Bt.Vars.has(ys, G.Ripe(), x):
  %less.none(1n+j, x, no) : Bt.Vars.has(ys, G.Ripe(), _)
  h

# LEMMAS
def ent(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +j: Nat, +rd: U32, +v: Mm.Buffers, +vs: Xs(), +ys: Xs(), h: Vars(k, two, tn, b, p, j, rd, v, vs, ys)) -> Bt.Vars.has(ys, G.Ent(), Gr.U(1n+j)):
  match h:
    case Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+en, _}}}}}}}}}}}}}, Tuple{_, Tuple{_, Tuple{_, _}}}}:
      %Nm.u32.from(1n+j) : Bt.Vars.has(ys, G.Ent(), _)
      en

def run(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +j: Nat, +rd: U32, +v: Mm.Buffers, +vs: Xs(), +ys: Xs(), h: Vars(k, two, tn, b, p, j, rd, v, vs, ys)) -> Bt.Vars.has(ys, Ma.Run(), 1):
  match h:
    case Tuple{_, Tuple{+a, _}}:
      a

def ready(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +j: Nat, +rd: U32, +v: Mm.Buffers, +vs: Xs(), +ys: Xs(), h: Vars(k, two, tn, b, p, j, rd, v, vs, ys)) -> {T.D(ys, G.Ready()) == U32.and(rd, To.Mask(1n+j)) : U32}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, +a}}}}:
      Ws.d(ys, G.Ready(), U32.and(rd, To.Mask(1n+j)), a)

def rests(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +j: Nat, +rd: U32, +v: Mm.Buffers, +vs: Xs(), +ys: Xs(), +u: Mm.Buffers, +sm: Sw.Small(two), +vw: S.View.of(u, 1n+k, two, v), +a44: S.Link.is(v, two, 44, Gr.U(1n+j)), +be: Lw.Below(two, v), +r: L.Room(ys), h: Vars(k, two, tn, b, p, j, rd, v, vs, ys)) -> Sv.Rests(two, 1n+k, ys):
  match h:
    case Tuple{Tuple{_, Tuple{+ba, Tuple{_, Tuple{_, Tuple{+rl, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+fa, _}}}}}}}}}}}}, Tuple{_, Tuple{+f, Tuple{+q, _}}}}:
      +no = {over(k, two, j, u, v, sm, vw, a44, be) : {U32.is_lt(Gr.U(1n+j), Tk.Val(v, two, 45)) == False{} : Bool}}
      (r, ((fa, rl), (ba, Ws.asks(ys, Gr.U(1n+j), Tk.Val(v, two, 45), fc(j, ys, f), rp(j, Tk.Val(v, two, 45), ys, no, q), no))))

def links(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +j: Nat, +rd: U32, +v: Mm.Buffers, +vs: Xs(), +ys: Xs(), +u: Mm.Buffers, +sm: Sw.Small(two), +vw: S.View.of(u, 1n+k, two, v), +a20: S.Link.is(v, two, 20, Gr.U(1n+j)), +a44: S.Link.is(v, two, 44, Gr.U(1n+j)), +be: Lw.Below(two, v), h: Vars(k, two, tn, b, p, j, rd, v, vs, ys)) ->
    Gc.And(S.Link.is(v, two, 44, T.D(ys, G.Fc())), Gc.And(S.Link.is(v, two, 21, T.D(ys, G.Join())), Gc.And(S.Link.is(v, two, 20, T.D(ys, G.Ent())), S.Link.is(v, two, 45, T.D(ys, G.Ripe()))))):
  match h:
    case Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+en, Tuple{+jo, _}}}}}}}}}}}}}}, Tuple{_, Tuple{+f, Tuple{+q, _}}}}:
      +no = {over(k, two, j, u, v, sm, vw, a44, be) : {U32.is_lt(Gr.U(1n+j), Tk.Val(v, two, 45)) == False{} : Bool}}
      (Ws.val(S.Link(v, two, 44), ys, G.Fc(), Gr.U(1n+j), fc(j, ys, f), a44), (Ws.val(S.Link(v, two, 21), ys, G.Join(), Tk.Val(v, two, 21), jo, Tk.val(u, two, 1n+k, v, 21n, {==}, sm, vw)),
        (Ws.val(S.Link(v, two, 20), ys, G.Ent(), Gr.U(1n+j), (%Nm.u32.from(1n+j) : Bt.Vars.has(ys, G.Ent(), _); en), a20), Ws.val(S.Link(v, two, 45), ys, G.Ripe(), Tk.Val(v, two, 45), rp(j, Tk.Val(v, two, 45), ys, no, q), Tk.val(u, two, 1n+k, v, 45n, {==}, sm, vw)))))

def has(c: S.Cpu, +k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +j: Nat, +rd: U32, +v: Mm.Buffers, +vs: Xs(), +ys: Xs(), +u: Mm.Buffers, +bs: Mm.Buffers, +sm: Sw.Small(two), +ks: Ks.Same(u, bs), +vw: S.View.of(u, 1n+k, two, v), +a20: S.Link.is(v, two, 20, Gr.U(1n+j)), +a44: S.Link.is(v, two, 44, Gr.U(1n+j)), +be: Lw.Below(two, v), rd6: Rr.Reads(c, bs, Ko.Start(1n+k, two)), rg: Rr.Regs(c, vs), +g: Vars(k, two, tn, b, p, j, rd, v, vs, ys), h: Vars(k, two, tn, b, p, j, rd, v, vs, ys)) -> Sv.Has(two, ys, v):
  match c rd6 rg h:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} Tuple{+a6, Tuple{+a7, Tuple{+a8, Tuple{+a9, +a10}}}} Tuple{+g6, Tuple{+g7, Tuple{+g8, Tuple{+g9, +g10}}}} Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+r1, Tuple{+r2, Tuple{+r3, Tuple{+r4, Tuple{+r5, _}}}}}}}}}}}}}}}}}}}, Tuple{_, Tuple{_, Tuple{_, _}}}}:
      (links(k, two, tn, b, p, j, rd, v, vs, ys, u, sm, vw, a20, a44, be, g), (Ws.word(two, 1n+k, 10n, Ma.Acc(), acc, u, bs, v, vs, ys, {==}, ks, vw, g10, r5, a10), (Ws.word(two, 1n+k, 9n, Ma.Sp(), sp, u, bs, v, vs, ys, {==}, ks, vw, g9, r4, a9), (Ws.word(two, 1n+k, 8n, Ma.Alt(), alt, u, bs, v, vs, ys, {==}, ks, vw, g8, r3, a8),
        (Ws.word(two, 1n+k, 7n, Ma.Fp(), fp, u, bs, v, vs, ys, {==}, ks, vw, g7, r2, a7), Ws.word(two, 1n+k, 6n, Ma.Pc(), pc, u, bs, v, vs, ys, {==}, ks, vw, g6, r1, a6))))))
