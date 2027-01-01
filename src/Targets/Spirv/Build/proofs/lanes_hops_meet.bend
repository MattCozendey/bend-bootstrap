# Meet.law: the path of the model and the way of the lane go together
# ===================================================================
#
# LAW meet: Meet.law of ./lanes_hops_law.bend. Cut there says, for the n steps of the path, that the model follows the front of the way (Cuts), or that it
# follows the whole way and then goes on beside the lane (Goes.on). In the first case the acts of the model are the front of as; in the second they are as and
# then more, and the two Pars are one.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../Link/proofs/ins.bend as I
import ../../Link/proofs/ins_walk.bend as Wk
import ../../Machine/proofs/host/mark.bend as Mk
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/more.bend as Mo
import ../../Model/shared/memory.bend as Mm
import ./lanes_follow.bend as F
import ./lanes_follow_cut.bend as Cu
import ./lanes_hops.bend as Ho
import ./lanes_hops_law.bend as Hl
import ./lanes_hops_step.bend as Hq
import ./lanes_says.bend as Sy
import ./lanes_state.bend as S
import ./lanes_track.bend as Tr
import ./lanes_ways.bend as Wy

# The front of the way
# --------------------

def cells.nil(n: Nat, +group: Bool, +two: Nat, +z: S.Cpu, +v: Mm.Buffers) -> Wy.Cells(n, Nil{}, group, two, z, v):
  match n:
    case 0n:
      Unit{}
    case 1n+_:
      Unit{}

# Cells says nothing of acts that are all among the first n
def cells.pre(bs: Tr.Acts(), +r: Tr.Acts(), +group: Bool, +two: Nat, +z: S.Cpu, +v: Mm.Buffers) -> Wy.Cells(List.length(&2, Tr.Act, List.append(&2, Tr.Act, bs, r)), bs, group, two, z, v):
  match bs:
    case Nil{}:
      cells.nil(List.length(&2, Tr.Act, r), group, two, z, v)
    case Con{_, +rest}:
      cells.pre(rest, r, group, two, z, v)

# the front of a way that the host served
def hosted.pre(bs: Tr.Acts(), +r: Tr.Acts(), +waits: Bool, +most: U32, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, h: F.Hosted(List.append(&2, Tr.Act, bs, r), waits, most, two, d, v)) -> F.Hosted(bs, waits, most, two, d, v):
  match bs h:
    case Nil{} _:
      Unit{}
    case Con{Tr.Act.host{+w}, +rest} Tuple{+b, Tuple{+x, +hr}}:
      (b, (x, hosted.pre(rest, r, b, most, two, d, w, hr)))
    case Con{Tr.Act.turn{}, +rest} Tuple{+d1, Tuple{+u, Tuple{+gs, Tuple{+st, +hr}}}}:
      (d1, (u, (gs, (st, hosted.pre(rest, r, False{}, most, two, d1, u, hr)))))
    case Con{Tr.Act.bulk{+d1, +u}, +rest} Tuple{+x, +hr}:
      (x, hosted.pre(rest, r, False{}, most, two, d1, u, hr))

def sub.zero(n: Nat) -> {Nat.sub(n, 0n) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

# Late says of the first n acts only that they are steps
def late.pre(bs: Tr.Acts(), +r: Tr.Acts(), +waits: Bool, +most: U32, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, h: F.Hosted(List.append(&2, Tr.Act, bs, r), waits, most, two, d, v)) -> Hl.Late(bs, List.length(&2, Tr.Act, List.append(&2, Tr.Act, bs, r)), two, d, v):
  match bs h:
    case Nil{} _:
      Unit{}
    case Con{Tr.Act.host{+w}, +rest} Tuple{+b, Tuple{_, +hr}}:
      +l = List.length(&2, Tr.Act, List.append(&2, Tr.Act, rest, r))
      (Unit{}, (%Equal.sym(Nat, Nat.sub(l, 0n), l, sub.zero(l)) : Hl.Late(rest, _, two, d, w); late.pre(rest, r, b, most, two, d, w, hr)))
    case Con{Tr.Act.turn{}, +rest} Tuple{+d1, Tuple{+u, Tuple{+gs, Tuple{+st, +hr}}}}:
      +l = List.length(&2, Tr.Act, List.append(&2, Tr.Act, rest, r))
      (d1, (u, (gs, (st, (%Equal.sym(Nat, Nat.sub(l, 0n), l, sub.zero(l)) : Hl.Late(rest, _, two, d1, u); late.pre(rest, r, False{}, most, two, d1, u, hr))))))
    case Con{Tr.Act.bulk{+d1, +u}, +rest} Tuple{_, +hr}:
      +l = List.length(&2, Tr.Act, List.append(&2, Tr.Act, rest, r))
      (%Equal.sym(Nat, Nat.sub(l, 0n), l, sub.zero(l)) : Hl.Late(rest, _, two, d1, u); late.pre(rest, r, False{}, most, two, d1, u, hr))

# the model follows the front of the way
def met.cuts(+ev: I.Env, +q: Ck.Rule, +ak: Mo.Asks, +a: Wk.Aim, +x: Ho.Spot, +b: Nt.Ins, +n: Nat, +group: Bool, +c: Md.Cfg, +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +zh: S.Cpu, +vh: Mm.Buffers,
  +ho: F.Hosted(as, False{}, I.Env.most(ev), Hq.Two(ev), d, v), +pa: Hl.Path(ev, q, ak, a, x, b, n, c), h: Cu.Cuts(n, c, Hq.Two(ev), I.Env.most(ev), as, d, v)) ->
    Hp.Ex(Tr.Acts(), bs => Hp.Ex(S.Cpu, d2 => Hp.Ex(Mm.Buffers, w => Hl.Met(ev, q, ak, a, x, b, n, bs, group, as, c, d, v, zh, vh, d2, w)))):
  (+ss, (+as2, (+last, (+d1, (+u, ((+ea, +es), (+so, +pr))))))) = h
  +bs = F.Lane.acts(ss)
  +ha = {(%Equal.sym(Tr.Acts(), List.append(&2, Tr.Act, bs, as2), as, ea) : F.Hosted(_, False{}, I.Env.most(ev), Hq.Two(ev), d, v); ho) : F.Hosted(List.append(&2, Tr.Act, bs, as2), False{}, I.Env.most(ev), Hq.Two(ev), d, v)}
  +ce = {(%ea : Wy.Cells(List.length(&2, Tr.Act, _), bs, group, Hq.Two(ev), zh, vh); cells.pre(bs, as2, group, Hq.Two(ev), zh, vh)) : Wy.Cells(List.length(&2, Tr.Act, as), bs, group, Hq.Two(ev), zh, vh)}
  +la = {(%ea : Hl.Late(bs, List.length(&2, Tr.Act, _), Hq.Two(ev), d, v); late.pre(bs, as2, False{}, I.Env.most(ev), Hq.Two(ev), d, v, ha)) : Hl.Late(bs, List.length(&2, Tr.Act, as), Hq.Two(ev), d, v)}
  (bs, (d1, (u, ((ss, (last, (({==}, es), (pa, ((so, pr), hosted.pre(bs, as2, False{}, I.Env.most(ev), Hq.Two(ev), d, v, ha)))))), ((as2, Inl{Equal.sym(Tr.Acts(), List.append(&2, Tr.Act, bs, as2), as, ea)}), (ce, la))))))
