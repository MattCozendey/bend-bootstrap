# The lane at the call knows what a lane that works knows (L.Knows)
# =================================================================
#
# zs: the variables of the first lane at the call, ds: the buffers there. It has no entry and no offer yet, and nothing of its work is open.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/lets.bend as Ls
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/pieces_text.bend as Pt
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/touched.bend as Tc
import ../../Shader/proofs/code.bend as C
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_lane.bend as L
import ./lanes_make_numbers.bend as Mn
import ./lanes_first_vars.bend as Fv
import ./lanes_first_known.bend as Fk
import ./lanes_first_knows.bend as Fn
import ./lanes_first_phase.bend as Fp
import ./lanes_first_saves.bend as Fs
import ./lanes_boots.bend as B
import ./lanes_boots_loop.bend as Bl
import ./lanes_boots_first.bend as Bf
import ./lanes_boots_halt.bend as Hl
import ./lanes_boots_near.bend as Ne
import ./lanes_boots_road.bend as Ro
import ./lanes_boots_seen.bend as Sn
import ./lanes_saves_on.bend as So
import ./lanes_epoch.bend as Ep
import ./lanes_links.bend as Ln
import ./lanes_idle_run.bend as Ir
import ../../Machine/proofs/width_text.bend as Wt

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

# What the variables say
# ----------------------

def Own(+md: U32) -> Ls.Sets():
  [Ls.Known{G.Me(), 0}, Ls.Known{G.On(), 1}, Ls.Known{G.Mode(), md}, Ls.Known{G.Stage(), 0}, Ls.Known{G.Aside(), 0}, Ls.Known{G.Fail(), 0}, Ls.Known{G.Goes(), 0}, Ls.Known{G.Again(), 0}, Ls.Known{G.Ent(), 0}, Ls.Known{G.Fc(), 0}, Ls.Known{G.Ripe(), 0}, Ls.Known{G.Aged(), 0}, Ls.Known{G.Join(), 0}, Ls.Known{G.Wish(), 0}, Ls.Known{G.Early.var(), 0}]

def Turn(+two: Nat, +w: Nat, +b: U32, +tn: U32) -> Ls.Sets():
  [Ls.Known{G.Base(), 0}, Ls.Known{Ma.Two(), Gr.U(two)}, Ls.Known{G.Rel(), Gr.U(Sl.Slice.links(two))}, Ls.Known{G.Turns(), tn}, Ls.Known{G.Bank(), b}, Ls.Known{G.Vars(), Gr.U(w)}, Ls.Known{Ma.Run(), 1}]

def own(+two: Nat, +md: U32, +ws: Vs(), +ys: Vs(), +f: B.Full(ws, Ma.Vars.count()), h: B.Idle(two, md, ys)) -> Ls.Has.all(Own(md), Bl.All(ws, ys)):
  match h:
    case Tuple{Tuple{+a1, Tuple{+a2, Tuple{+a3, Tuple{+a4, +a5}}}}, Tuple{Tuple{+b1, Tuple{+b2, Tuple{+b3, +b4}}}, Tuple{Tuple{+c1, Tuple{+c2, Tuple{+c3, Tuple{_, +c5}}}}, Tuple{Tuple{+d1, Tuple{+d2, +d3}}, _}}}}:
      (Bl.own(ws, ys, G.Me(), 0, f, a1, {==}), (Bl.own(ws, ys, G.On(), 1, f, a2, {==}), (Bl.own(ws, ys, G.Mode(), md, f, a4, {==}), (Bl.own(ws, ys, G.Stage(), 0, f, a5, {==}), (Bl.own(ws, ys, G.Aside(), 0, f, d1, {==}), (Bl.own(ws, ys, G.Fail(), 0, f, c5, {==}), (Bl.own(ws, ys, G.Goes(), 0, f, c1, {==}), (Bl.own(ws, ys, G.Again(), 0, f, c2, {==}),
        (Bl.own(ws, ys, G.Ent(), 0, f, b1, {==}), (Bl.own(ws, ys, G.Fc(), 0, f, b2, {==}), (Bl.own(ws, ys, G.Ripe(), 0, f, b3, {==}), (Bl.own(ws, ys, G.Aged(), 0, f, b4, {==}), (Bl.own(ws, ys, G.Join(), 0, f, c3, {==}), (Bl.own(ws, ys, G.Wish(), 0, f, d2, {==}), (Bl.own(ws, ys, G.Early.var(), 0, f, d3, {==}), Unit{})))))))))))))))

def rel(+two: Nat, +md: U32, +ws: Vs(), +ys: Vs(), +f: B.Full(ws, Ma.Vars.count()), h: B.Idle(two, md, ys)) -> S.Vars.has(Bl.All(ws, ys), G.Rel(), Gr.U(Sl.Slice.links(two))):
  match h:
    case Tuple{Tuple{_, Tuple{_, Tuple{+a3, _}}}, _}:
      Bl.own(ws, ys, G.Rel(), Gr.U(Sl.Slice.links(two)), f, a3, {==})

# the value 2 of Late only in the mode of a new array
def Late(+md: U32, +zs: Vs()) -> Data:
  Gc.Alt(S.Vars.has(zs, G.Late.var(), 0), Gc.And({md == G.Mode.new() : U32}, S.Vars.has(zs, G.Late.var(), 2)))

def late.if(+md: U32, +ws: Vs(), +ys: Vs(), +f: B.Full(ws, Ma.Vars.count()), h: Gc.Alt(B.Own.is(ys, G.Late.var(), 0), B.Looks(md, ys))) -> Late(md, Bl.All(ws, ys)):
  match h:
    case Inl{+a}:
      Inl{Bl.own(ws, ys, G.Late.var(), 0, f, a, {==})}
    case Inr{Tuple{+e, Tuple{+a, _}}}:
      Inr{(e, Bl.own(ws, ys, G.Late.var(), 2, f, a, {==}))}

def late(+two: Nat, +md: U32, +ws: Vs(), +ys: Vs(), +f: B.Full(ws, Ma.Vars.count()), h: B.Idle(two, md, ys)) -> Late(md, Bl.All(ws, ys)):
  match h:
    case Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{+l, _}}}}, _}}}:
      late.if(md, ws, ys, f, l)

# What the buffers say
# --------------------

def Words(+ds: Mm.Buffers, +two: Nat, +tn: U32, +b: U32, +md: U32, +cl: U32) -> Data:
  Gc.And(Gc.And({Me.Read(ds, 3, 4) == Some{Gr.U(two)} : Mu()}, {Me.Read(ds, 0, 2) == Some{tn} : Mu()}),
    Gc.And(S.Link.is(ds, two, G.At.parity(), b), Gc.And(S.Link.is(ds, two, G.At.mode(), md), Gc.And(S.Link.is(ds, two, G.At.park(), 0), Gc.And(S.Link.is(ds, two, G.At.class(), cl), S.Link.is(ds, two, G.At.echo(), 0))))))

def holds(+two: Nat, +ds: Mm.Buffers, +x: U32, +hx: S.Link.is(ds, two, 63, x)) -> V.Holds(1n, 63, x, Fp.Rs(two), 0, ds):
  Ep.root(ds, two, Ln.Halves(two), 63, x, Ln.halves(two), {==}, hx)

# the phase of a lane with no entry is 0, whatever its last offer says
def phase.at(+zs: Vs(), +ds: Mm.Buffers, +two: Nat, +sm: Sw.Small(two), +r: Ls.Room(zs), +h: Ls.Has.all(Fp.Known(two, 0n, 0), zs), +hb: Bt.Vars.has(zs, G.Base(), 0), +hp: Bt.Vars.has(zs, G.Phase(), 0), x: Hp.Ex(U32, x => S.Link.is(ds, two, 63, x))) -> L.Stays(L.Phase.code(), 0, Me.St{zs, ds}):
  match x:
    case Tuple{+x, +hx}:
      Fp.still.of(zs, ds, two, 0n, 0, 0, sm, {==}, r, h, hb, hp, (x, (holds(two, ds, x, hx), {==})))

def learns(+md: U32, +zs: Vs(), +ds: Mm.Buffers, +hm: Bt.Vars.has(zs, G.Mode(), md), +ha: Bt.Vars.has(zs, G.Aged(), 0), +he: Bt.Vars.has(zs, G.Ent(), 0), +hj: Bt.Vars.has(zs, G.Join(), 0), h: Late(md, zs)) -> L.Learns(Me.St{zs, ds}):
  match h:
    case Inl{+a}:
      Inl{a}
    case Inr{Tuple{+e, +a}}:
      Inr{Inr{((a, ha), ((%e : Bt.Vars.has(zs, G.Mode(), _); hm), (he, hj)))}}

def flat(+zs: Vs(), +w: Mm.Buffers, +ds: Mm.Buffers, +e: {Mm.Buffers.at(w, 2) == Mm.Buffers.at(ds, 2) : Maybe<&2, Mm.Buffer>}, h: Sn.Flat(zs, w)) -> Gc.Alt({Me.Read(ds, 2, 0) == Some{0} : Mu()}, Hp.Ex(U32, f => Gc.And(L.Var(Me.St{zs, ds}, G.Flat(), f), {U32.is_eq(f, 0) == False{} : Bool}))):
  match h:
    case Inl{+a}:
      Inl{(%Ro.word(w, ds, 2, 0, e) : {_ == Some{0} : Mu()}; a)}
    case Inr{Tuple{+f, Tuple{+a, +n}}}:
      Inr{(f, (a, n))}

def rel.sum(+zs: Vs(), +two: Nat, +h: Bt.Vars.has(zs, G.Rel(), Gr.U(Sl.Slice.links(two)))) -> Bt.Vars.has(zs, G.Rel(), U32.add(Gr.U(Nat.double(Ln.Halves(two))), 0)):
  %Equal.sym(U32, U32.add(Gr.U(Nat.double(Ln.Halves(two))), 0), Gr.U(Sl.Slice.links(two)), Ir.rel.is(two)) : Bt.Vars.has(zs, G.Rel(), _)
  h

# LEMMA
def knows(+t: N.Turn, +d: M.Disp, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +zs: Vs(), +w: Mm.Buffers, +ds: Mm.Buffers, +tn: U32, +md: U32, +cl: U32, +r: Ls.Room(zs), +sm: Sw.Small(M.Turn.two(t)), +hs: S.Control.is(ds, 0, 0), +ep: N.Lane.link(ds, M.Turn.two(t), 0n, G.At.epoch(), L.Turn.e(t)), +few: S.Yes(U32.is_lt(U32.inc(L.Turn.e(t)), 4294967294)),
    +ln: {List.length(&2, U32, zs) == List.length(&2, U32, M.Vars(d)) : Nat}, +e2: {Mm.Buffers.at(w, 2) == Mm.Buffers.at(ds, 2) : Maybe<&2, Mm.Buffer>}, +l63: Hp.Ex(U32, x => S.Link.is(ds, M.Turn.two(t), 63, x)), +cc: Mn.Class(cl), +ha: Bt.Vars.has(zs, G.Allowed(), 0), +hp: Bt.Vars.has(zs, G.Phase(), 0), +pc: Bt.Vars.has(zs, G.Piece(), Pt.Piece.of(cl)), +fl: Sn.Flat(zs, w), +la: Late(md, zs),
    o: Ls.Has.all(Own(md), zs), q: Ls.Has.all(Turn(M.Turn.two(t), M.Turn.w(t), N.Other(L.Turn.r(t)), tn), zs), m: Words(ds, M.Turn.two(t), tn, N.Other(L.Turn.r(t)), md, cl)) -> L.Knows(L.Here{t, d, 0n, w0, most, a, j, us}, Me.St{zs, ds}):
  match o q m:
    case Tuple{+me, Tuple{+ho, Tuple{+hm, Tuple{_, Tuple{+has, Tuple{+hf, Tuple{+hg, Tuple{+hag, Tuple{+he, Tuple{+hc, Tuple{_, Tuple{+hae, Tuple{+hj, Tuple{+hw, Tuple{+hea, _}}}}}}}}}}}}}}} Tuple{+ba, Tuple{+tw, Tuple{+re, Tuple{+ht, Tuple{+hb, Tuple{+hv, _}}}}}} Tuple{Tuple{+c4, +c2}, Tuple{+l1, Tuple{+l2, Tuple{+l3, Tuple{+l4, +l6}}}}}:
      +two = M.Turn.two(t)
      +own = {(me, (ba, (tw, (re, Unit{})))) : Ls.Has.all(Fv.Own(two), zs)}
      ((Fk.fixed(zs, ds, two, tn, r, c4, c2, own, ht, ho), (Fk.words(zs, ds, two, N.Other(L.Turn.r(t)), md, 0, cl, r, own, (hb, (hm, (has, (pc, Unit{})))), l1, l2, l3, l4, cc), (hb, (hv, ln)))), ({==},
        ((Inl{ha}, (Inl{(hw, hea)}, (flat(zs, w, ds, e2, fl), Inr{Inl{hw}}))), (hf, (hg, (hag, (learns(md, zs, ds, hm, hae, he, hj, la), (ep, (phase.at(zs, ds, two, sm, r, (rel.sum(zs, two, re), (ba, (he, (hc, Unit{})))), ba, hp, l63), (few, (Fn.sound(zs, ds, r, ba, hs), l6)))))))))))
