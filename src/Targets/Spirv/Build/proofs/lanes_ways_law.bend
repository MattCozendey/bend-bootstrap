# Ways.law from Ways.hops.law
# ===========================
#
# Ways.hops.law of ./lanes_hops.bend (open) says the same way, and of each turn what it is for Native. Without these clauses it is Ways.law of ./lanes_ways.bend

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/host/model.bend as Md
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/ins.bend as I
import ../../Link/proofs/ins_walk.bend as Wk
import ../../Link/proofs/ruled_ins.bend as Iq
import ../../Link/proofs/ruled_ins_hop.bend as Hr
import ../../Link/proofs/ruled_ins_walk.bend as Wr
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_block.bend as Bl
import ./lanes_track.bend as Tr
import ./lanes_says.bend as Sy
import ./lanes_ways.bend as Wy
import ./lanes_hops.bend as Hs
import ./lanes_hops_more.bend as Hm
import ../../Machine/proofs/host/more.bend as Mo

def reaches(+w: Wy.Want, +group: Bool, +a: Wk.Aim, +ev: I.Env, +q: Ck.Rule, +ak: Mo.Asks, +ps: Bl.Spots(), +two: Nat, +x: Hs.Spot, +nf: Nat, +z: S.Cpu, +v: Mm.Buffers, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, h: Hs.Reaches(w, group, a, ev, q, ak, ps, two, x, nf, z, v, as, zh, vh)) ->
  Wy.Reaches(w, group, a, ev, q, ps, two, nf, z, v, as, zh, vh):
  (bs, (z2, (u, (hs, (al, (far, (tr, ((me, _), r))))))) ) = h
  (bs, (z2, (u, (hs, (al, (far, (tr, (me, r))))))))

def of(+l: Nat, +group: Bool, +ev: I.Env, +st: I.St, +f: Nt.Fn, +us: Bl.Words(), +c: Nt.Ins, +z: S.Cpu, +v: Mm.Buffers, +nf: Nat, +q: Ck.Rule, +ak: Mo.Asks, +ps: Bl.Spots(), +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers,
  h: Sigma<&2, &1, List<&2, Bool>, oks => Wy.Fair.all(l, ev, st, us, c, z, v, nf, q, as, oks) & Hs.Aims.all(l, group, ev, st, f, us, c, z, v, nf, q, ak, ps, as, zh, vh, oks)>) ->
  Sigma<&2, &1, List<&2, Bool>, oks => Wy.Fair.all(l, ev, st, us, c, z, v, nf, q, as, oks) & Wy.Aims.all(l, group, ev, st, f, us, c, z, v, nf, q, ps, as, zh, vh, oks)>:
  (+oks, (fair, all)) = h
  (oks, (fair, +a => +w => g => t => reaches(w, group, a, ev, q, ak, ps, Nat.double(I.Env.top(ev)), Hs.Spot{nf, f, us, st, oks}, nf, z, v, as, zh, vh, all(a)(w)(g)(t))))

def asked(+l: Nat, +group: Bool, +ev: I.Env, +st: I.St, +f: Nt.Fn, +us: Bl.Words(), +c: Nt.Ins, +z: S.Cpu, +v: Mm.Buffers, +nf: Nat, +q: Ck.Rule, +ps: Bl.Spots(), +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers,
  m: Sigma<&2, &1, Mo.Asks, ak => Hm.Follows.any(ak, q, ev)>, hops: @+ak: Mo.Asks -> Hm.Follows.any(ak, q, ev) -> Sigma<&2, &1, List<&2, Bool>, oks => Wy.Fair.all(l, ev, st, us, c, z, v, nf, q, as, oks) & Hs.Aims.all(l, group, ev, st, f, us, c, z, v, nf, q, ak, ps, as, zh, vh, oks)>) ->
  Sigma<&2, &1, List<&2, Bool>, oks => Wy.Fair.all(l, ev, st, us, c, z, v, nf, q, as, oks) & Wy.Aims.all(l, group, ev, st, f, us, c, z, v, nf, q, ps, as, zh, vh, oks)>:
  (+ak, mo) = m
  of(l, group, ev, st, f, us, c, z, v, nf, q, ak, ps, as, zh, vh, hops(ak)(mo))

# LAW Ways.law, from Ways.hops.law and the law of what each turn does
def ways(hops: Hs.Ways.hops.law(), more: Hm.Follows.law()) -> Wy.Ways.law():
  +l => +group => +ev => +st => +f => +us => +c => +z => +v => +nf => +q => +ps => +as => +zh => +vh => +hh => h1 => h2 => +h3 => h4 => +h5 => +h6 => h7 => h8 => h9 => h10 => h11 =>
    asked(l, group, ev, st, f, us, c, z, v, nf, q, ps, as, zh, vh, more(ev)(q)(h3)(h5)(h6), +ak => mo => hops(l)(group)(ev)(st)(f)(us)(c)(z)(v)(nf)(q)(ak)(ps)(as)(zh)(vh)(hh)(h1)(h2)(h3)(h4)(h5)(h6)(h7)(h8)(h9)(h10)(h11)(mo))
