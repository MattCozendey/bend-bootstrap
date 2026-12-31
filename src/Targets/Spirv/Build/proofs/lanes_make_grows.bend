# Pieces.make moves the end of the memory only up
# ==============================================
#
# LEMMA grows: the word 14 of the first lane before and after the run, and that the second end is no earlier. LEMMA up: so the run is one that Ends.up of lanes_ground.bend allows.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/pieces_text.bend as Pt
import ../../Link/proofs/rel.bend as Lr
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_links.bend as Ln
import ./lanes_make_numbers.bend as Mn
import ./lanes_make_words.bend as Mw
import ./lanes_make_places.bend as Mp
import ./lanes_make_regs.bend as Mr
import ./lanes_make_space.bend as Ms
import ./lanes_make_memory.bend as Mx
import ./lanes_clean_code.bend as Cc
import ../../Link/proofs/frames.bend as Fm
import ../../Code/impl.bend as Cd
import ../../../../Shared/proofs/double.bend as Db
import ./lanes_make_common.bend as Mc
import ./lanes_make_end.bend as En
import ./lanes_ground.bend as E

def Grown(+bs: Mm.Buffers, +cs: Mm.Buffers, +a: Nat, +b: Nat) -> Data:
  Gc.And(Gc.And(Cc.Adr(bs, 14n, a), Cc.Low(a)), Gc.And(Gc.And(Cc.Adr(cs, 14n, b), Cc.Low(b)), Gc.Le(a, b)))

def wider(+a: Nat, +b: Nat, +h: Gc.Le(a, b)) -> Gc.Le(Mn.W(a), Mn.W(b)):
  %Equal.sym(Nat, Mn.W(a), Mn.T(13n, a), Fm.mul.times2(13n, a)) : Gc.Le(_, Mn.W(b))
  %Equal.sym(Nat, Mn.W(b), Mn.T(13n, b), Fm.mul.times2(13n, b)) : Gc.Le(Mn.T(13n, a), _)
  Db.times2.le(13n, a, b, h)

# LEMMA
def grows(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +v: Mm.Buffers, +n: U32, +p: Bool, +g: Bool, +x0: U32, +fp: U32, +pd: U32, +fx: U32, +w: U32, +cl: U32, +le: U32, +ep: U32, +top: Nat, +p0: Nat, +qq: Nat, +cs: Mm.Buffers, +nn: Lr.Nums, +af: Ms.After(vs, bs, two, v, n, p, g, x0, fp, pd, fx, w, cl, le, ep, top, cs), +al: V.All(Mw.Next(p, g, x0, fp, pd, fx, w, Pt.Piece.of(cl), Mw.X(bs, two, 1n, G.At.many()), Mw.X(bs, two, 1n, G.At.base()), Mw.X(bs, two, 1n, G.At.live()), Mw.X(bs, two, 1n, G.At.ground()), Mw.X(bs, two, 1n, G.At.hole()), Mw.X(bs, two, 1n, G.At.back()), Mw.X(bs, two, 1n, U32.add(G.At.back(), 1)), Mw.X(bs, two, 1n, U32.add(G.At.back(), 2)), Mw.X(bs, two, 1n, U32.add(G.At.back(), 3)), Mw.X(bs, two, 1n, U32.add(G.At.back(), 4)), Mw.X(bs, two, 1n, U32.add(G.At.back(), 5)), Mw.X(bs, two, 1n, G.At.full()), Mw.X(bs, two, 1n, G.At.short()), Mw.X(bs, two, 1n, G.At.need()), Mw.X(bs, two, 1n, G.At.mode()), Mw.X(bs, two, 1n, G.At.class()), Mw.X(bs, two, 1n, G.At.less()), Mw.X(bs, two, 1n, G.At.epoch()), Mw.X(bs, two, 0n, 0), Mw.X(bs, two, 0n, 3), Mw.X(bs, two, 0n, 4), Mw.X(bs, two, 0n, 16), Mw.X(bs, two, 0n, 18), Mw.X(bs, two, 0n, 20), Mw.X(bs, two, 0n, 22), Mw.X(bs, two, 0n, 23), Mw.X(bs, two, 0n, 24), Mw.X(bs, two, 0n, 26), Mw.X(bs, two, 0n, 27), Mw.X(bs, two, 0n, 28), Mw.X(bs, two, 0n, G.Pages.used()), Mw.X(bs, two, 0n, G.Pages.all()), Mw.X(bs, two, 0n, G.Reg.start()), Mw.X(bs, two, 0n, G.Reg.old()), Mw.X(bs, two, 0n, G.Reg.lim()), Mw.X(bs, two, 0n, G.Reg.slide())), Ln.Areas(Ln.Halves(two)), 0, cs), kn: Mc.Known(vs, bs, two, v, n, p, g, x0, fp, pd, fx, w, cl, le, ep, top, p0, qq), +hp: Nat, +lim: Nat, +base: Nat, +old: Nat, +next: Nt.Wd, idle: Cc.Idle(nn, bs, hp, lim, base, old, Mn.W(p0), next)) -> Grown(bs, cs, Mn.W(p0), Mn.W(Mr.Pages.next(g, p0, w, cl, le, ep, top))):
  match kn idle:
    case Tuple{(+e24, (+ecl, ((+ele, +eep), (+near, +hc)))), ((+e28, +eg), (+ro, (+a, (+hq, +b))))} Tuple{(_, (_, (_, (_, (+a28, +a29))))), _}:
      +hp0 = {K.le.trans(p0, qq, U32.to_nat(65535), a, Mx.q.most(qq, b)) : Gc.Le(p0, U32.to_nat(65535))}
      +nx = {Mr.Pages.next(g, p0, w, cl, le, ep, top) : Nat}
      +most = {Mr.next.most(g, p0, Nat.add(Mn.Nursery.pages(cl), Mn.Next(U32.to_nat(Pt.Most(w, le, ep)), N.Piece.pages(cl), Mn.Pages(top))), U32.to_nat(65535), hp0, Mr.q.most(w, cl, le, ep, top, ro)) : Gc.Le(nx, U32.to_nat(65535))}
      (((a28, a29), En.near(Mn.W(p0), Mn.whole.near(p0, hp0))), (((
          (%Equal.sym(U32, Cd.Low8(Mn.W(Mr.Pages.next(g, p0, w, cl, le, ep, top))), S.Bytes(Mn.W(Mr.Pages.next(g, p0, w, cl, le, ep, top))), Mp.low8(Mn.W(Mr.Pages.next(g, p0, w, cl, le, ep, top)))) : {Me.Read(cs, 0, 28) == Some{_} : Maybe<&2, U32>}; %Mr.ends(vs, bs, two, v, n, p, g, x0, fp, pd, fx, w, cl, le, ep, top, e24, ecl, ele, eep, near, hc, p0, ro, e28) : {Me.Read(cs, 0, 28) == Some{_} : Maybe<&2, U32>}; Mr.at.r28(vs, bs, two, v, n, p, g, x0, fp, pd, fx, w, cl, le, ep, top, cs, al)),
          Ms.zero(vs, bs, two, v, n, p, g, x0, fp, pd, fx, w, cl, le, ep, top, cs, 29, af, {==}, {==}, a29)), En.near(Mn.W(Mr.Pages.next(g, p0, w, cl, le, ep, top)), Mn.whole.near(nx, most))),
        wider(p0, nx, Mr.more(vs, bs, two, v, n, p, g, x0, fp, pd, fx, w, cl, le, ep, top, e24, ecl, ele, eep, near, hc, p0, ro, hp0, e28, eg, p0, K.le.refl(p0)))))

def up(+bs: Mm.Buffers, +cs: Mm.Buffers, +a: Nat, +b: Nat, h: Grown(bs, cs, a, b)) -> E.Ends.up(bs, cs):
  match h:
    case ((+x, +lx), ((+y, +ly), +le)):
      En.later(bs, cs, a, b, x, lx, y, ly, le)

# as N.Check.ends says it of the first checkpoint
def ends(+bs: Mm.Buffers, +cs: Mm.Buffers, +a: Nat, +b: Nat, +to: Nt.Wd, +full: Nat, +end: Nat, +e: {end == a : Nat}, +lt: Cc.Low(Gc.Wd.place(to)), +lf: Cc.Low(full), h: Grown(bs, cs, a, b)) -> N.Check.ends(cs, to, full, end):
  match h:
    case (_, ((+y, +ly), +le)):
      ((b, (y, (ly, (%Equal.sym(Nat, end, a, e) : Gc.Le(_, b); le)))), (lt, lf))
