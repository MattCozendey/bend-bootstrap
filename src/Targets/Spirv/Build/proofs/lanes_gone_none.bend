# The result that a lane waits for is nobody else's own work
# =========================================================
#
# The record of the offer i1 says something, so it is no new record: no task has it as its own work, and nobody offers it. LEMMA none: as ./lanes_gone_swap.bend asks, for the state after some offers were given. ./lanes_gone_owner.bend has the parts.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_deal_free.bend as Df
import ./lanes_give.bend as Gv
import ./lanes_gone_lists.bend as Gl
import ./lanes_gone_owner.bend as Oo
import ./lanes_left_case.bend as Ca
import ./lanes_main.bend as M
import ./lanes_now.bend as N
import ./lanes_rest.bend as Re
import ./lanes_state.bend as S

def Xs() -> Data:
  List<&2, U32>

def others(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +a: S.All, +us: Re.Tasks(), +cl: S.Cells, +cs: Mm.Buffers, +p: U32, +n: U32, +z: U32, +i1: Nat, +b: Bool, +x: U32, +sm: Sw.Small(N.Prog.two(g)), +wh: M.Whole(cs, 1), +sp: Gc.Spots.has(N.Cells.notes(cl), i1, S.Record.words()), +hw: S.Note.is(cs, i1, U32.add(2, Me.Bit(b)), x), +nx: {U32.is_eq(x, 0) == False{} : Bool}, h: N.Others.now.far(ix, N.Turn{g, q, s, r, e, wd}, o, a, us, cl, cs, p, n, z)) -> {S.Nats.has(S.Tasks.owns(N.All.tasks(a)), i1) == False{} : Bool}:
  match h:
    case Tuple{Tuple{Tuple{_, Tuple{+re, _}}, _}, Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{_, Tuple{_, +fr}}}, Tuple{Tuple{+ec, _}, +la}}}}}:
      Oo.not.owned(g, q, s, r, e, wd, o, cs, i1, b, x, cl, N.All.tasks(a), S.Said.ids(N.All.said(a)), p, n, z, sm, re, wh, Df.near.note(cl, N.Prog.layout(g), cs, i1, re, wh, sp), hw, nx, ec, la, fr)

def owned(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +i1: Nat, +x: U32, +sm: Sw.Small(N.Prog.two(g)), +wh: M.Whole(cs, 1), +sp: Gc.Spots.has(N.Cells.notes(cl), i1, S.Record.words()), +hw: S.Note.is(cs, i1, U32.add(2, Me.Bit(Bool.not(c))), x), +nx: {U32.is_eq(x, 0) == False{} : Bool}, h: Ca.Mode(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl)) -> {S.Nats.has(S.Tasks.owns(N.All.tasks(a)), i1) == False{} : Bool}:
  match b h:
    case True{} Tuple{+m0, Tuple{+p, Tuple{+n, Tuple{+z, Tuple{Tuple{+ot, _}, _}}}}}:
      others(Some{j}, g, q, s, Me.Bit(c), e, wd, 1n+k, a, N.All.tasks(a), cl, cs, p, n, z, i1, Bool.not(c), x, sm, wh, sp, hw, nx, ot)
    case False{} Tuple{+p, Tuple{+n, Tuple{+z, Tuple{+ot, _}}}}:
      others(None{}, g, q, s, Me.Bit(c), e, wd, 1n+k, a, S.Tasks.rest(N.All.tasks(a)), cl, cs, p, n, z, i1, Bool.not(c), x, sm, wh, sp, hw, nx, ot)

# LEMMA
def owns.give(a: S.All, +l: Nat, +n: Nat, +i1: Nat, +h: {S.Nats.has(S.Tasks.owns(N.All.tasks(a)), i1) == False{} : Bool}) -> {S.Nats.has(S.Tasks.owns(N.All.tasks(Gv.All.give(l, n, a))), i1) == False{} : Bool}:
  match a h:
    case S.All{+ts, +ss, +ck} +h:
      %Equal.sym(List<&2, Nat>, S.Tasks.owns(Gv.Tasks.give(l, n, ts)), S.Tasks.owns(ts), Gv.owns(ts, l, n)) : {S.Nats.has(_, i1) == False{} : Bool}
      h

def wants(a: S.All, h: S.All.once(a)) -> S.Yes(S.Nats.once(S.Tasks.wants(N.All.tasks(a)))):
  match a h:
    case S.All{_, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, x}}}}:
      x

def none(+a: S.All, +n: Nat, +t: S.Task, +xs: Re.Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +k: Nat, +i1: Nat, +o1: S.Offer, +r1: Nc.Beside, +f1: S.Frames(), +cx: Ss.Call, +es: List<&2, S.Entry>, +ys: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +ea: {Gv.All.give(1n+k, n, a) == S.All{Gl.Real(Con{t, xs}, id, o, fs, 1n+k, i1, o1, r1, f1, cx, es, ys), ss, ck} : S.All}, +ob: S.All.once(S.All{Gl.Real(Con{t, xs}, id, o, fs, 1n+k, i1, o1, r1, f1, cx, es, ys), ss, ck}), +h: {S.Nats.has(S.Tasks.owns(N.All.tasks(a)), i1) == False{} : Bool}) ->
    {S.Nats.has(List.append(&2, Nat, S.Tasks.owns(Gl.Real(Con{t, xs}, id, o, fs, 1n+k, i1, o1, r1, f1, cx, es, ys)), N.Tasks.open(Gl.Real(Con{t, xs}, id, o, fs, 1n+k, i1, o1, r1, f1, cx, es, ys))), i1) == False{} : Bool}:
  +ts = {Gl.Real(Con{t, xs}, id, o, fs, 1n+k, i1, o1, r1, f1, cx, es, ys) : Re.Tasks()}
  Oo.not.both(S.Tasks.owns(ts), N.Tasks.open(ts), i1, (%ea : {S.Nats.has(S.Tasks.owns(N.All.tasks(_)), i1) == False{} : Bool}; owns.give(a, 1n+k, n, i1, h)), Oo.not.open(Con{t, xs}, Some{S.Own{id, o, fs}}, S.Hand.leaves{1n+k}, i1, o1, r1, f1, cx, es, ys, wants(S.All{ts, ss, ck}, ob)))
