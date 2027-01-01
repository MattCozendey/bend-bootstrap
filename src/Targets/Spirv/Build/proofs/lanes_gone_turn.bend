# The turn of a lane that gives its work up
# =========================================
#
# LEMMA turn: the room that it has (./lanes_gone_goes.bend), and the save behind its pass (./lanes_gone_took.bend), in the memory U of the pass. v: its slice before the pass. rv: the word Ready.

import Base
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
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/writes.bend as W
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_again_runs.bend as Ru
import ./lanes_back_save.bend as Sb
import ./lanes_ends_on.bend as Eo
import ./lanes_five_saves.bend as Fs5
import ./lanes_ghost.bend as Gh
import ./lanes_gives_two.bend as Gt2
import ./lanes_gone_goes.bend as Gg
import ./lanes_gone_now.bend as Gn
import ./lanes_gone_pass.bend as Gp
import ./lanes_gone_took.bend as Gt
import ./lanes_gone_words.bend as Gw
import ./lanes_lane_vars.bend as Lv
import ./lanes_last_turn.bend as Lt2
import ./lanes_left_reads.bend as Ld
import ./lanes_links.bend as Ln
import ./lanes_main.bend as M
import ./lanes_now.bend as N
import ./lanes_quits_done.bend as Qd
import ./lanes_quits_on.bend as Qon
import ./lanes_quits_run.bend as Qr2
import ./lanes_quits_turn.bend as Qu
import ./lanes_rest.bend as Re
import ./lanes_rests_known.bend as Kn
import ./lanes_state.bend as S
import ./lanes_steps.bend as Ns
import ./lanes_waits_now.bend as Wn

def Xs() -> Data:
  List<&2, U32>

def Es() -> Data:
  List<&2, S.Entry>

def Turn(+g: N.Prog, +l: Nat, +cl: S.Cells, +id: Nat, +es: Es(), +b: U32, +u: Mm.Buffers, +ys: Xs(), +c1: Mm.Buffers, +e: U32) -> Data:
  Hp.Ex(S.Space, s => Hp.Ex(Nat, en => Hp.Ex(Nt.Wd, x => Hp.Ex(Mm.Buffers, vu => Hp.Ex(Mm.Buffers, v => Hp.Ex(Xs(), us => Hp.Ex(Mm.Buffers, y => Hp.Ex(Mm.Buffers, w => Gc.And(Qu.Goes(g, l, N.Cells.lanes(cl), s, en, x, vu, u, e), Qu.Took(g, l, cl, Nil{}, id, es, b, u, ys, c1, v, us, y, w))))))))))

def turn.of(+g: N.Prog, +l: Nat, +cl: S.Cells, +id: Nat, +es: Es(), +b: U32, +u: Mm.Buffers, +ys: Xs(), +c1: Mm.Buffers, +e: U32, +v: Mm.Buffers, +v2: Mm.Buffers, r: Gg.Room(g, l, cl, v, u, e), h: Gt.Took(g, l, cl, id, es, b, u, ys, c1, v2)) -> Turn(g, l, cl, id, es, b, u, ys, c1, e):
  match r h:
    case Tuple{+s, Tuple{+en, Tuple{+x, +go}}} Tuple{+us, Tuple{+y, Tuple{+w, +tk}}}:
      (s, (en, (x, (v, (v2, (us, (y, (w, (go, tk)))))))))

def not.zero(+x: U32, +h: {U32.is_eq(x, 0) == False{} : Bool}) -> {U32.is_ne(U32.or(x, 0), 0) == True{} : Bool}:
  Lt2.or.zero(x, (%Equal.sym(Bool, U32.is_eq(x, 0), False{}, h) : {Bool.not(_) == True{} : Bool}; {==}))

# what the slice says, also where the cells are another tree
def zero(+two: Nat, +l: Nat, +cs: Mm.Buffers, +dd: Mm.Buffer, +v: Mm.Buffers, +v2: Mm.Buffers, +ys: Xs(), +sm: Sw.Small(two), +o: Gh.Only(cs, Ru.U(cs, dd)), +hb: S.Vars.has(ys, G.Base(), Ln.Start(l, two)), +vw: S.View.of(cs, l, two, v), +vu: S.View.of(Ru.U(cs, dd), l, two, v2), +s0: S.Control.is(v, 0, 0)) -> S.Control.is(v2, 0, 0):
  Eo.status(two, ys, Ru.U(v, dd), v2, Ru.U(cs, dd), Ln.Start(l, two), Gt.sees(two, l, ys, Ru.U(cs, dd), Ru.U(v, dd), sm, hb, Gh.view(two, l, cs, Ru.U(cs, dd), v, dd, W.with.same(cs, 1, dd), o, vw)), Gt.sees(two, l, ys, Ru.U(cs, dd), v2, sm, hb, vu), Ru.ctl(v, dd, 0, 0, s0))

def size(+two: Nat, +l: Nat, +u: Mm.Buffers, +v: Mm.Buffers, +sm: Sw.Small(two), +vu: S.View.of(u, l, two, v)) -> {W.Size(Sb.With(two, 5, v), 1) == W.Size(u, 1) : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, W.Size(Sb.With(two, 5, v), 1), W.Size(v, 1), W.Size(u, 1), St.do.size(v, 0, Gt2.Lk17(two), 5, 1, Sb.in17(two, v, Gt.sized(two, v, sm, Qr2.size(u, l, two, v, vu)))), Qon.size.view(l, two, v, u, vu))

# LEMMA
def turn(+g: N.Prog, +k: Nat, +cl: S.Cells, +cs: Mm.Buffers, +dd: Mm.Buffer, +c1: Mm.Buffers, +ys: Xs(), +v: Mm.Buffers, +vs: Xs(), +tn: U32, +b: Bool, +p: U32, +rv: U32, +e: U32, +id: Nat, +o: S.Offer, +fs: S.Frames(), +es: Es(), +i1: Nat, +o1: S.Offer, +f1: S.Frames(), +sl: Se.Small(1n+k), +hl: Gc.Le(2n+k, 64n), +ro: Re.Room(N.Prog.two(g)), +sm: Sw.Small(N.Prog.two(g)), +wh: M.Whole(Ru.U(cs, dd), 1),
  +ha: L.Has.all(Gp.Stay(1n+k, N.Prog.two(g), tn, b, p, 2n+List.length(&2, S.Entry, es), rv, vs), ys), +hf: Bt.Vars.has(ys, G.Fail(), 1), +go: Gw.Went(5, N.Prog.two(g), 1n+k, Ru.U(cs, dd), c1), +oo: Gh.Only(cs, Ru.U(cs, dd)), +vw: S.View.of(cs, 1n+k, N.Prog.two(g), v), +s0: S.Control.is(v, 0, 0), +n8: Gc.Le(2n+List.length(&2, S.Entry, es), 8n), +to: Qd.Told(N.Prog.layout(g), cl, id, Con{Fs5.Last(i1, o1, f1), es}, Ru.U(cs, dd)),
  h: Gg.Goes(g, k, S.Own{id, o, fs}, es, i1, cl, Ru.U(cs, dd), e)) -> Turn(g, 1n+k, cl, id, Con{Fs5.Last(i1, o1, f1), es}, Me.Bit(b), Ru.U(cs, dd), ys, c1, e):
  match h:
    case Tuple{+v2, Tuple{+r, Tuple{+vu, Tuple{+ow, +wt}}}}:
      +two = N.Prog.two(g)
      +l = {1n+k : Nat}
      +u = {Ru.U(cs, dd) : Mm.Buffers}
      +e1 = {Con{Fs5.Last(i1, o1, f1), es} : Es()}
      +wr = {K.p2.fst(L.Has.all(Lv.Where(l, two, tn), ys), K.P2(L.Has.all(Kn.Lent(l, b, p), ys), Bt.Vars.has(ys, G.Vars(), Ns.D(vs, G.Vars()))), Gn.places(l, two, tn, b, p, 2n+List.length(&2, S.Entry, es), rv, vs, ys, ha)) : L.Has.all(Lv.Where(l, two, tn), ys)}
      +hb = {Wn.base(l, two, tn, ys, wr) : Bt.Vars.has(ys, G.Base(), Ln.Start(l, two))}
      turn.of(g, l, cl, id, e1, Me.Bit(b), u, ys, c1, e, v2, Sb.With(two, 5, v2), r,
        Gt.took(g, l, cl, u, c1, v2, ys, id, o, fs, es, i1, o1, f1, 2n+List.length(&2, S.Entry, es), Me.Bit(b), rv, Gr.U(l), 0, K.le.trans(1n+l, 2n+k, 64n, K.le.refl(2n+k), hl), ro, sm, Gn.room(vs, ys, Gn.vars(l, two, tn, b, p, 2n+List.length(&2, S.Entry, es), rv, vs, ys, ha)), Gn.known(l, two, tn, b, p, 2n+List.length(&2, S.Entry, es), rv, vs, ys, hf, ha), hb,
          not.zero(Gr.U(l), Ld.not.first(k, sl)), vu, go, zero(two, l, cs, dd, v, v2, ys, sm, oo, hb, vw, vu, s0), ow, wt, n8, K.le.refl(2n+List.length(&2, S.Entry, es)), Qd.has(Sb.With(two, 5, v2), u, N.Prog.layout(g), cl, id, e1, b, wh, size(two, l, u, v2, sm, vu), to)))
