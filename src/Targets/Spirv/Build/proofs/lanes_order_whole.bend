import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../Link/proofs/ins.bend as I
import ../../Link/proofs/ins_walk.bend as Wk
import ../../Link/proofs/rel.bend as Lr
import ../../Machine/proofs/host/more.bend as Mo
import ../../Model/shared/memory.bend as Mm
import ./lanes_block.bend as Bl
import ./lanes_follow.bend as F
import ./lanes_hops.bend as Hs
import ./lanes_framed.bend as Fd
import ./lanes_now.bend as N
import ./lanes_order_frames.bend as Fm
import ./lanes_sent.bend as Se
import ./lanes_state.bend as S
import ./lanes_track.bend as Tr
import ./lanes_turns_order.bend as Oo
import ./lanes_ways.bend as Wy
import Base
import ./lanes_hops_law.bend as Hl

# The forks of a way in their order
# =================================
#
# LEMMA order: Ways.order.law of ./lanes_turns_order.bend, from Ways.beside.law of ./lanes_hops_law.bend. That law has the order of the frames that the model makes (Frames of ./lanes_sent.bend), and the lane pushes some of them, in their order (forks of ./lanes_order_frames.bend).

def order.part(as: Hl.Lists(), +n: Lr.Nums, +ks: N.Halfs(), +hs: N.Halfs(), h: Fd.Ordered(as, n, ks), p: Fm.Part(hs, ks)) -> Fd.Ordered(as, n, hs):
  match as h:
    case None{} _:
      Unit{}
    case Some{+ls} o:
      Fm.pushed(ls, n, ks, hs, o, p)

def ordered(+as: Hl.Lists(), +ev: I.Env, +two: Nat, +z: S.Cpu, +v: Mm.Buffers, +bs: Tr.Acts(), +z2: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), t: Tr.Track(bs, two, z, v, z2, u, hs), h: Hl.Beside(as, ev, two, z, v, bs, z2, u)) -> Fd.Ordered(as, I.Env.n(ev), hs):
  (+ss, (+c, (+c2, (+last, (+e, (+p, +o)))))) = h
  order.part(as, I.Env.n(ev), Se.Frames(F.Model.steps(ss), c, I.Env.most(ev)), hs, o, Fm.forks(ss, two, I.Env.most(ev), False{}, last, c, z, v, c2, z2, u, hs, p, (%e : Tr.Track(_, two, z, v, z2, u, hs); t)))

def reaches(+l: Nat, +as0: Hl.Lists(), +w: Wy.Want, +group: Bool, +a: Wk.Aim, +ev: I.Env, +q: Ck.Rule, +ak: Mo.Asks, +ps: Bl.Spots(), +two: Nat, +x: Hs.Spot, +nf: Nat, +z: S.Cpu, +v: Mm.Buffers, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers,
  h: Hl.Reaches(l, as0, w, group, a, ev, q, ak, ps, two, x, nf, z, v, as, zh, vh)) -> Oo.Reaches(l, as0, w, group, a, ev, q, ak, ps, two, x, nf, z, v, as, zh, vh):
  (+bs, (+z2, (+u, (+hs, (h1, (h2, (+h3, ((h4, (h5, (h6, h7))), h8)))))))) = h
  (bs, (z2, (u, (hs, (h1, (h2, (h3, ((h4, (h5, (h6, ordered(as0, ev, two, z, v, bs, z2, u, hs, h3, h7)))), h8))))))))

def all(+l: Nat, +group: Bool, +ev: I.Env, +st: I.St, +f: Nt.Fn, +us: Bl.Words(), +c: Nt.Ins, +z: S.Cpu, +v: Mm.Buffers, +nf: Nat, +q: Ck.Rule, +ak: Mo.Asks, +ps: Bl.Spots(), +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +oks: List<&2, Bool>, fair: Wy.Fair.all(l, ev, st, us, c, z, v, nf, q, as, oks), go: Hl.Aims(l, group, ev, st, f, us, c, z, v, nf, q, ak, ps, as, zh, vh, oks)) -> Wy.Fair.all(l, ev, st, us, c, z, v, nf, q, as, oks) & Oo.Aims.all(l, group, ev, st, f, us, c, z, v, nf, q, ak, ps, as, zh, vh, oks):
  (fair, +a => +w => +as0 => hi => hg => ht => ha => reaches(l, as0, w, group, a, ev, q, ak, ps, Nat.double(I.Env.top(ev)), Hs.Spot{nf, f, us, st, oks}, nf, z, v, as, zh, vh, go(a)(w)(as0)(hi)(hg)(ht)(ha)))

def some(+l: Nat, +group: Bool, +ev: I.Env, +st: I.St, +f: Nt.Fn, +us: Bl.Words(), +c: Nt.Ins, +z: S.Cpu, +v: Mm.Buffers, +nf: Nat, +q: Ck.Rule, +ak: Mo.Asks, +ps: Bl.Spots(), +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers,
  h: Sigma<&2, &1, List<&2, Bool>, oks => Wy.Fair.all(l, ev, st, us, c, z, v, nf, q, as, oks) & Hl.Aims(l, group, ev, st, f, us, c, z, v, nf, q, ak, ps, as, zh, vh, oks)>) -> Sigma<&2, &1, List<&2, Bool>, oks => Wy.Fair.all(l, ev, st, us, c, z, v, nf, q, as, oks) & Oo.Aims.all(l, group, ev, st, f, us, c, z, v, nf, q, ak, ps, as, zh, vh, oks)>:
  (+oks, (fair, go)) = h
  (oks, all(l, group, ev, st, f, us, c, z, v, nf, q, ak, ps, as, zh, vh, oks, fair, go))

# LEMMA
def order(way: Hl.Ways.beside.law()) -> Oo.Ways.order.law():
  +l => +group => +ev => +st => +f => +us => +c => +z => +v => +nf => +q => +ak => +ps => +as => +zh => +vh => +hh => p1 => p2 => p3 => p4 => p5 => p6 => p7 => p8 => p9 => p10 => p11 => p12 =>
    some(l, group, ev, st, f, us, c, z, v, nf, q, ak, ps, as, zh, vh, way(l)(group)(ev)(st)(f)(us)(c)(z)(v)(nf)(q)(ak)(ps)(as)(zh)(vh)(hh)(p1)(p2)(p3)(p4)(p5)(p6)(p7)(p8)(p9)(p10)(p11)(p12))
