# The turn of a lane that gives its work up, when the first lane began a new epoch
# ================================================================================
#
# As ./lanes_gone_goes.bend and ./lanes_gone_turn.bend, for the state "off": it does not say that the spaces have whole pages, and ./lanes_quits_off.bend does not ask it. LEMMA goes, LEMMA turn.

import Base
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/group.bend as G
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/search.bend as Se
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_again_runs.bend as Ru
import ./lanes_apart.bend as Ap
import ./lanes_back_save.bend as Sb
import ./lanes_five_saves.bend as Fs5
import ./lanes_ghost.bend as Gh
import ./lanes_gone_goes.bend as Gg
import ./lanes_gone_now.bend as Gn
import ./lanes_gone_pass.bend as Gp
import ./lanes_gone_took.bend as Gt
import ./lanes_gone_turn.bend as Gu2
import ./lanes_gone_words.bend as Gw
import ./lanes_lane_vars.bend as Lv
import ./lanes_left_reads.bend as Ld
import ./lanes_links.bend as Ln
import ./lanes_main.bend as M
import ./lanes_now.bend as N
import ./lanes_quits_done.bend as Qd
import ./lanes_quits_off.bend as Qo2
import ./lanes_quits_on.bend as Qon
import ./lanes_quits_turn.bend as Qu
import ./lanes_rest.bend as Re
import ./lanes_rests_known.bend as Kn
import ./lanes_room.bend as Ro2
import ./lanes_state.bend as S
import ./lanes_steps.bend as Ns
import ./lanes_waits_now.bend as Wn

def Xs() -> Data:
  List<&2, U32>

def Es() -> Data:
  List<&2, S.Entry>

def Room(+g: N.Prog, +j: Nat, +cs: S.Cells, +v: Mm.Buffers, +u: Mm.Buffers, +e: U32) -> Data:
  Hp.Ex(S.Space, s => Hp.Ex(Nat, en => Hp.Ex(Nt.Wd, x => Qo2.Goes(g, j, N.Cells.lanes(cs), s, en, x, v, u, e))))

def Goes(+g: N.Prog, +j: Nat, +wn: S.Own, +es: Es(), +id: Nat, +cs: S.Cells, +u: Mm.Buffers, +e: U32) -> Data:
  Hp.Ex(Mm.Buffers, v => Gc.And(Room(g, j, cs, v, u, e), Gc.And(S.View.of(u, 1n+j, N.Prog.two(g), v), Gc.And(S.Own.at(Some{wn}, v, N.Prog.two(g)), N.Waits.at(v, N.Prog.two(g), Some{wn}, es, id)))))

def put(+g: N.Prog, +j: Nat, +cs: S.Cells, +v: Mm.Buffers, +u: Mm.Buffers, +e: U32, +s: S.Space, +of: Ap.Of(N.Cells.lanes(cs), 1n+j, s), vw: S.View.of(u, 1n+j, N.Prog.two(g), v), ec: S.Link.is(v, N.Prog.two(g), G.At.echo(), 0), en: S.Link.is(v, N.Prog.two(g), G.At.epoch(), e), h: Ro2.Moved(g, 1n+j, s, v)) -> Room(g, j, cs, v, u, e):
  match h:
    case Tuple{+en2, Tuple{+x, Tuple{Tuple{+a, Tuple{_, b}}, c}}}:
      (s, (en2, (x, ((of, (a, b)), (c, (vw, (ec, en)))))))

def lane(+g: N.Prog, +j: Nat, +wn: S.Own, +es: Es(), +id: Nat, +r: Nc.Beside, +fs: S.Frames(), +cs: S.Cells, +u: Mm.Buffers, +v: Mm.Buffers, +e: U32, +s: S.Space, +re: N.Cells.real(N.Prog.layout(g), u, cs), +vw: S.View.of(u, 1n+j, N.Prog.two(g), v), +ep: S.Link.is(v, N.Prog.two(g), G.At.epoch(), e), +of: Ap.Of(N.Cells.lanes(cs), 1n+j, s), h: N.Lane.leaves(g, 1n+j, Some{wn}, es, r, fs, id, cs, s, v)) -> Goes(g, j, wn, es, id, cs, u, e):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{_, +ec}}, Tuple{_, Tuple{_, Tuple{+wt, Tuple{_, +rr}}}}}}}}}}}}}:
      (v, (put(g, j, cs, v, u, e, s, of, vw, ec, ep, Gg.moved(g, j, s, v, Gg.holds(N.Prog.layout(g), cs, 1n+j, s, u, v, Qon.size.view(1n+j, N.Prog.two(g), v, u, vw), of, re), Gg.rests(N.Prog.nums(g), cs, v, s, rr))), (vw, (Gg.own(v, N.Prog.two(g), wn, es, id, wt), wt))))

# LEMMA
def goes(+g: N.Prog, +b: U32, +e: U32, +said: List<&2, Nat>, +cs: S.Cells, +u: Mm.Buffers, +j: Nat, +wn: S.Own, +es: Es(), +id: Nat, +o: S.Offer, +r: Nc.Beside, +fs: S.Frames(), +re: N.Cells.real(N.Prog.layout(g), u, cs), h: N.Task.leaves(g, b, e, said, cs, u, S.Task{Some{wn}, S.Hand.leaves{1n+j}, S.Point.waits{id, o, r, fs}, es})) -> Goes(g, j, wn, es, id, cs, u, e):
  match h:
    case Tuple{_, Tuple{_, Tuple{+v, Tuple{+vw, Tuple{Tuple{+ep, _}, Tuple{_, Tuple{+s, Tuple{+of, +la}}}}}}}}:
      lane(g, j, wn, es, id, r, fs, cs, u, v, e, s, re, vw, ep, of, la)

def Turn(+g: N.Prog, +j: Nat, +cl: S.Cells, +id: Nat, +es: Es(), +b: U32, +u: Mm.Buffers, +ys: Xs(), +c1: Mm.Buffers, +e: U32) -> Data:
  Hp.Ex(S.Space, s => Hp.Ex(Nat, en => Hp.Ex(Nt.Wd, x => Hp.Ex(Mm.Buffers, vu => Hp.Ex(Mm.Buffers, v => Hp.Ex(Xs(), us => Hp.Ex(Mm.Buffers, y => Hp.Ex(Mm.Buffers, w => Gc.And(Qo2.Goes(g, j, N.Cells.lanes(cl), s, en, x, vu, u, e), Qu.Took(g, 1n+j, cl, Nil{}, id, es, b, u, ys, c1, v, us, y, w))))))))))

def turn.of(+g: N.Prog, +j: Nat, +cl: S.Cells, +id: Nat, +es: Es(), +b: U32, +u: Mm.Buffers, +ys: Xs(), +c1: Mm.Buffers, +e: U32, +v: Mm.Buffers, +v2: Mm.Buffers, r: Room(g, j, cl, v, u, e), h: Gt.Took(g, 1n+j, cl, id, es, b, u, ys, c1, v2)) -> Turn(g, j, cl, id, es, b, u, ys, c1, e):
  match r h:
    case Tuple{+s, Tuple{+en, Tuple{+x, +go}}} Tuple{+us, Tuple{+y, Tuple{+w, +tk}}}:
      (s, (en, (x, (v, (v2, (us, (y, (w, (go, tk)))))))))

# LEMMA
def turn(+g: N.Prog, +k: Nat, +cl: S.Cells, +cs: Mm.Buffers, +dd: Mm.Buffer, +c1: Mm.Buffers, +ys: Xs(), +v: Mm.Buffers, +vs: Xs(), +tn: U32, +b: Bool, +p: U32, +rv: U32, +e: U32, +id: Nat, +o: S.Offer, +fs: S.Frames(), +es: Es(), +i1: Nat, +o1: S.Offer, +f1: S.Frames(), +sl: Se.Small(1n+k), +hl: Gc.Le(2n+k, 64n), +ro: Re.Room(N.Prog.two(g)), +sm: Sw.Small(N.Prog.two(g)), +wh: M.Whole(Ru.U(cs, dd), 1),
  +ha: L.Has.all(Gp.Stay(1n+k, N.Prog.two(g), tn, b, p, 2n+List.length(&2, S.Entry, es), rv, vs), ys), +hf: Bt.Vars.has(ys, G.Fail(), 1), +go: Gw.Went(5, N.Prog.two(g), 1n+k, Ru.U(cs, dd), c1), +oo: Gh.Only(cs, Ru.U(cs, dd)), +vw: S.View.of(cs, 1n+k, N.Prog.two(g), v), +s0: S.Control.is(v, 0, 0), +n8: Gc.Le(2n+List.length(&2, S.Entry, es), 8n), +to: Qd.Told(N.Prog.layout(g), cl, id, Con{Fs5.Last(i1, o1, f1), es}, Ru.U(cs, dd)),
  h: Goes(g, k, S.Own{id, o, fs}, es, i1, cl, Ru.U(cs, dd), e)) -> Turn(g, k, cl, id, Con{Fs5.Last(i1, o1, f1), es}, Me.Bit(b), Ru.U(cs, dd), ys, c1, e):
  match h:
    case Tuple{+v2, Tuple{+r, Tuple{+vu, Tuple{+ow, +wt}}}}:
      +two = N.Prog.two(g)
      +l = {1n+k : Nat}
      +u = {Ru.U(cs, dd) : Mm.Buffers}
      +e1 = {Con{Fs5.Last(i1, o1, f1), es} : Es()}
      +wr = {K.p2.fst(L.Has.all(Lv.Where(l, two, tn), ys), K.P2(L.Has.all(Kn.Lent(l, b, p), ys), Bt.Vars.has(ys, G.Vars(), Ns.D(vs, G.Vars()))), Gn.places(l, two, tn, b, p, 2n+List.length(&2, S.Entry, es), rv, vs, ys, ha)) : L.Has.all(Lv.Where(l, two, tn), ys)}
      +hb = {Wn.base(l, two, tn, ys, wr) : Bt.Vars.has(ys, G.Base(), Ln.Start(l, two))}
      turn.of(g, k, cl, id, e1, Me.Bit(b), u, ys, c1, e, v2, Sb.With(two, 5, v2), r,
        Gt.took(g, l, cl, u, c1, v2, ys, id, o, fs, es, i1, o1, f1, 2n+List.length(&2, S.Entry, es), Me.Bit(b), rv, Gr.U(l), 0, K.le.trans(1n+l, 2n+k, 64n, K.le.refl(2n+k), hl), ro, sm, Gn.room(vs, ys, Gn.vars(l, two, tn, b, p, 2n+List.length(&2, S.Entry, es), rv, vs, ys, ha)), Gn.known(l, two, tn, b, p, 2n+List.length(&2, S.Entry, es), rv, vs, ys, hf, ha), hb,
          Gu2.not.zero(Gr.U(l), Ld.not.first(k, sl)), vu, go, Gu2.zero(two, l, cs, dd, v, v2, ys, sm, oo, hb, vw, vu, s0), ow, wt, n8, K.le.refl(2n+List.length(&2, S.Entry, es)), Qd.has(Sb.With(two, 5, v2), u, N.Prog.layout(g), cl, id, e1, b, wh, Gu2.size(two, l, u, v2, sm, vu), to)))
