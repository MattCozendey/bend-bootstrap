# Where the lane stands
# =====================
#
# The lane is between its call and the next one (Past.call of ./lanes_inside_goes.bend). LEMMA stood: the place p of the last call is then the place of its space at the call, its watched frames are before its nursery, and the two halves of their last word are numbers. So the lemmas on the turn (./lanes_inside_did.bend) may be used.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_own_rule.bend as Os
import ./lanes_block.bend as Bl
import ./lanes_inside_store.bend as Sr
import ./lanes_inside_ahead.bend as Ah
import ./lanes_lane.bend as L
import ./lanes_rest.bend as Re
import ./lanes_jump_rest.bend as Jr
import ./lanes_inside_counts.bend as Ct
import ./lanes_here_thin.bend as Ht
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nms
import ./lanes_behind_here.bend as Bh
import ./lanes_behind_open.bend as Bop
import ./lanes_inside_goes.bend as Go
import ./lanes_next_turn.bend as Nx
import ./lanes_meets.bend as Mt
import ../../../../Compiler/Runtime/proofs/gc_write.bend as Gw
import ../../../../Compiler/Runtime/proofs/lane_room.bend as Lm
import ../../../../Compiler/Runtime/proofs/lane_regs.bend as Rpl
import ../../../../Shared/proofs/numop.bend as Nop
import ./lanes_enter_begins.bend as Eb
import ./lanes_inside_law.bend as I
import ./lanes_inside_step.bend as Ist
import ./lanes_behind_jump.bend as Bj
import ./lanes_host_starts.bend as Hs
import ../../../../Compiler/Runtime/proofs/lane_collect.bend as Lc2
import ../../../../Compiler/Runtime/proofs/gc_ensure.bend as En2
def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# The watched frames are before the nursery
# -----------------------------------------

def Words(g: Hp.Eng) -> Nat:
  match g:
    case Hp.Eng{+pages, _, _}:
      Nat.mul(pages, Nt.Page.words())

# the nursery starts before the end of the memory
def reach(+y: Rt.Layout, +q: Rpl.Places, r: Gc.Regs, +new: Os.Spots(), +old: Os.Spots(), +bf: Gc.Le(Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), Lm.Old(q)), h: Lc2.Fits(y, q, r, new, old)) -> Gc.Le(Lm.Start(q), Gc.Regs.end(r)):
  match r h:
    case Gc.Regs{+hp, +l, +from, +to, +top, _, +end, _} Inl{Tuple{_, Tuple{+sf, Tuple{+a, Tuple{+ag, +te}}}}}:
      +old2 = Lm.Old(q)
      K.le.trans(Lm.Start(q), hp, end, Gw.fit.le(new, Lm.Start(q), hp, sf), K.le.trans(hp, old2, end, K.le.trans(hp, Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), old2, a, bf), K.le.trans(old2, top, end, Gw.old.le(from, to, old, old2, top, ag), te)))
    case Gc.Regs{+hp, +l, +from, +to, +top, _, +end, _} Inr{Tuple{_, Tuple{+sb, Tuple{+ol, Tuple{_, Tuple{_, Tuple{_, Tuple{+le, _}}}}}}}}:
      +old2 = Lm.Old(q)
      K.le.trans(Lm.Start(q), old2, end, K.le.trans(Lm.Start(q), Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), old2, sb, bf), K.le.trans(old2, l, end, ol, K.le.trans(l, Nat.add(Rt.Layout.spare(y), l), end, K.le.right(Rt.Layout.spare(y), l), le)))

# w words of 32 bits and the watched ones: a number
def cap.fits(+w: Nat, +p: Nat, +h: Gc.Le(Nat.add(960n, w), Nat.mul(p, Nt.Page.words())), +g: Gc.Le(p, N.Pages.most())) -> Yes(Nu.fits(Nms.n32(), Ct.Cap(w))):
  +x = {Nat.add(959n, w) : Nat}
  +f = {Nu.fits.more(30n, 2n, Nop.bit(True{}, x), Nop.fits.bit(True{}, x, 29n, Eb.fits29(x, p, h, g))) : Yes(Nu.fits(32n, Nop.bit(True{}, x)))}
  %Ct.cap.half(w) : Yes(Nu.fits(Nms.n32(), _))
  %K.add.comm(1n, Nat.double(Nat.add(w, 959n))) : Yes(Nu.fits(Nms.n32(), _))
  %K.add.comm(959n, w) : Yes(Nu.fits(Nms.n32(), Nat.add(1n, Nat.double(_))))
  f

def Near(+start: Nat, +w: Nat) -> Data:
  Gc.And(Gc.Le(Nat.add(960n, w), start), Yes(Nu.fits(Nms.n32(), Ct.Cap(w))))

def near.of(+start: Nat, +w: Nat, g: Hp.Eng, +end: Nat, +ee: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, en: En2.Engine(g), +a: Gc.Le(Nat.add(960n, w), start), +b: Gc.Le(start, end)) -> Near(start, w):
  match g ee en:
    case Hp.Eng{+pages, +max, _} +ee Tuple{+c, +d}:
      (a, cap.fits(w, pages, (%ee : Gc.Le(Nat.add(960n, w), _); K.le.trans(Nat.add(960n, w), start, end, a, b)), K.le.trans(pages, max, N.Pages.most(), c, d)))

def Start(s: S.Space) -> Nat:
  match s:
    case S.Space{+start, _, _, _, _, _}:
      start

# the place p0 at the call
def near.at(x: Ss.Fix, +l: Nat, +y: Rt.Layout, +cs: S.Cells, s: S.Space, p: Bl.Where, +m: Os.Words(), g: Hp.Eng, +zs: Gc.Tree, wh: Bl.Where.is(l, y, cs, s, p), h: Bl.Lane.tight(x, p, Bl.Space.here(s, m, g), zs)) -> Near(Start(s), Os.Where.list(p)):
  match x s p g wh h:
    case Ss.Fix{+y2, +lq, +max, _, _} S.Space{+start, +lim, +base, +old, +r, S.Lay{+new, +olds}} Bl.Where{+q, +us, +ks, +w, +k, +far} Hp.Eng{+pg, +mx, +oks} Tuple{+eq, _} Tuple{Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{+wst, Tuple{+bf, _}}}, _}}}, Tuple{Tuple{_, Tuple{_, Tuple{+fi, Tuple{+ee, Tuple{+en, _}}}}}, _}}:
      +e2 = {Equal.cong(Rpl.Places, Nat, t => Lm.Start(t), q, Rpl.Places{start, lim, old}, eq) : {Lm.Start(q) == start : Nat}}
      %e2 : Near(_, w)
      near.of(Lm.Start(q), w, Hp.Eng{pg, mx, oks}, Gc.Regs.end(r), ee, en, wst, reach(y2, q, r, new, olds, bf, fi))

def near.to(s: S.Space, p: Bl.Where, +w: Nat, +e: {w == Os.Where.list(p) : Nat}, h: Near(Start(s), w)) -> Ct.Near(s, p):
  match s p e h:
    case S.Space{+start, _, _, _, _, _} Bl.Where{_, _, _, +v, _, _} +e h:
      %e : Near(start, _)
      h

# Each place that fits to the call
# --------------------------------

def space.of(+n9: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, +m: Os.Words(), +ks: Os.Spots(), +s: S.Space, +p: Bl.Where, +p0: Bl.Where, +big: Gc.Le(Hs.Word.count(), n9), +e: {Jr.Fix.y(x) == N.Prog.layout(g) : Rt.Layout}, +wh: Bl.Where.is(l, N.Prog.layout(g), Ht.Thin(l, m, ks, s), s, p), +of: {S.Spaces.of(N.Cells.lanes(cs), l) == Some{s} : Maybe<&2, S.Space>}, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)),
  pl: Jr.Placed(l, x, s, p0), ne: Near(Start(s), Os.Where.list(p0))) -> Gc.And(Sr.Stand(n9, g, x, l, cs, m, ks, s, p), Ct.Near(s, p)):
  (+pc, (+f, +ea)) = pl
  +eb = {Jr.base.of(l, N.Prog.layout(g), Ht.Thin(l, m, ks, s), s, p, wh) : {Nat.add(Os.Where.list(p), S.Watch.words()) == Jr.Base(s) : Nat}}
  ((((big, e), (wh, (pc, Jr.four(Os.Where.list(p0), Os.Where.list(p), Jr.Base(s), f, ea, eb)))), (of, (hl, ro))),
    near.to(s, p, Os.Where.list(p0), Equal.trans(Nat, Os.Where.list(p0), Nat.sub(Jr.Base(s), S.Watch.words()), Os.Where.list(p), Equal.sym(Nat, Nat.sub(Jr.Base(s), S.Watch.words()), Os.Where.list(p0), Os.base.sub(Os.Where.list(p0), Jr.Base(s), ea)), Os.base.sub(Os.Where.list(p), Jr.Base(s), eb)), ne))

# LEMMA. The lane stands at the call c: then each place p of its space is as ./lanes_inside_store.bend and ./lanes_inside_counts.bend want it
def placed(+n9: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, c: Mt.Pose, +z: S.Cpu, +u: Mm.Buffers, +m: Os.Words(), +ks: Os.Spots(), +p: Bl.Where, +big: Gc.Le(Hs.Word.count(), n9), +wh: Bl.Where.is(l, N.Prog.layout(g), Ht.Thin(l, m, ks, Nx.Pose.space(c)), Nx.Pose.space(c), p), +of: {S.Spaces.of(N.Cells.lanes(cs), l) == Some{Nx.Pose.space(c)} : Maybe<&2, S.Space>}, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)),
  h: Mt.Here(g, x, l, c, z, u, Ht.Thin(l, m, ks, Nx.Pose.space(c)))) -> Gc.And(Sr.Stand(n9, g, x, l, cs, m, ks, Nx.Pose.space(c), p), Ct.Near(Nx.Pose.space(c), p)):
  match c wh of h:
    case Mt.Pose{+d, +k, +m2, +s, +zs} +wh +of Tuple{_, Tuple{_, Tuple{_, Tuple{+p0, Tuple{+e, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+w0, Tuple{+ti, Tuple{_, Tuple{_, Tuple{+ha, _}}}}}}}}}}}}}}}}:
      +ct = {Ht.Thin(l, m, ks, s) : S.Cells}
      +y = {N.Prog.layout(g) : Rt.Layout}
      space.of(n9, g, x, l, cs, m, ks, s, p, p0, big, Jr.layout(g, x, u, ha), wh, of, hl, ro, Jr.tight(x, l, y, ct, s, p0, S.Cells.mem(ct), e, zs, w0, ti), near.at(x, l, y, ct, s, p0, S.Cells.mem(ct), e, zs, w0, ti))

# The place at the last call
# --------------------------

# what the lane stands on, at the way from c to its last call
def Stood(+h: L.Here, +cs: S.Cells, +s: S.Space, at: Ah.At, +pg: Nat, +p: Bl.Where) -> Data:
  match at:
    case Ah.At{_, _, +m, +ks, _, _, _}:
      +l = L.Here.l(h)
      Gc.And(Sr.Stand(Hs.Word.count(), Ist.Prog(I.Tn(h)), Go.Fx(h, pg), l, cs, Bh.Mem(l, m), ks, s, p), Ct.Near(s, p))

def last.where(+g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, +c: Mt.Pose, +d: Mt.Pose, +p: Bl.Where, +n: Nat, +zh: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), h: Go.Last(g, x, l, cs, c, d, p, n, zh, w, hs)) -> Bl.Where.is(l, N.Prog.layout(g), cs, Nx.Pose.space(c), p):
  (((+bl, _), _), (_, (_, (_, ((_, +wh), _))))) = h
  Bj.where.back(l, N.Prog.layout(g), cs, Mt.Pose.mem(d), Nx.Pose.space(c), Nx.Pose.space(d), p, Bj.like.far(n, N.Prog.blocks(g), c, d, bl), wh)

# LEMMA
def stood(+h: L.Here, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +cs: S.Cells, +s: S.Space, +k: Nt.Wd, at: Ah.At, now: Ah.Now, +pg: Nat, +d: Mt.Pose, +p: Bl.Where, +n: Nat, +of: Ah.Space.is(L.Here.l(h), cs, s), +hl: Gc.Le(1n+L.Here.l(h), 64n), +ro: Re.Room(Go.Two(h)), pc: Go.Past.call(h, own, c, es, s, k, at, now, pg, d, p, n)) -> Stood(h, cs, s, at, pg, p):
  match at now pc:
    case Ah.At{+x0, +u0, +m, +ks, +hs, +ns, +ms} Ah.Now{+j, +z, +w, +t, +last} Tuple{+be, Tuple{+hq, +la}}:
      +l = L.Here.l(h)
      +g = Ist.Prog(I.Tn(h))
      +cp = {Bop.Pose(own, c, es, ns, k, Bh.Mem(l, m), s) : Mt.Pose}
      placed(Hs.Word.count(), g, Go.Fx(h, pg), l, cs, cp, x0, u0, Bh.Mem(l, m), ks, p, K.le.refl(Hs.Word.count()), last.where(g, Go.Fx(h, pg), l, Ht.Thin(l, Bh.Mem(l, m), ks, s), cp, d, p, n, z, w, hq, la), of, hl, ro, be)
