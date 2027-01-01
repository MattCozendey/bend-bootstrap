# The machine at the start of the next call
# =========================================
#
# LEMMA started: what Next of ./lanes_meets.bend says of the machine z there. Its frame is one of a call at the depth 1, its first word is that of the function of the call, and a slice has two words for each word of a frame.

import Base
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Model/shared/memory.bend as Mm
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/rel.bend as Lr
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/impl.bend as Rt
import ./lanes_behind_slot.bend as Bs
import ./lanes_block.bend as Bl
import ./lanes_calls_slot.bend as Cs
import ./lanes_links.bend as Ln
import ./lanes_words.bend as Lw
import ./lanes_meets.bend as Mt
import ./lanes_now.bend as N
import ./lanes_program.bend as Pr
import ./lanes_state.bend as S
import ./lanes_turns.bend as Tu

def Cpu.started(+n: Lr.Nums, +top: Nat, +e: Ss.Call, z: S.Cpu) -> Data:
  match z:
    case S.Cpu{+pc, +fp, _, _, _}:
      Cs.Started(n, top, e, fp, pc)

def Facts(g: N.Prog, +e: Ss.Call, +z: S.Cpu) -> Data:
  match g:
    case N.Prog{_, +n, _, +top, +two, _}:
      Gc.And({two == Nat.double(top) : Nat}, Cpu.started(n, top, e, z))

def call.of(+n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +l: Nat, +c: Ss.Call, +w: Nt.Wd, x: S.Cpu, +v: Mm.Buffers, cs: S.Cells, +s: S.Space, h: N.Call.at(n, ms, top, l, c, w, x, v, cs, s)) -> Cpu.started(n, top, c, x):
  match x cs h:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} S.Cells{_, _, _, _} Tuple{+bank, Tuple{+at, Tuple{_, Tuple{Tuple{_, Tuple{+e, _}}, Tuple{+p, Tuple{+q, _}}}}}}:
      ((bank, e), (at, (p, q)))

def double.of(q: Ss.Fix, +bs: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +v: Mm.Buffers, h: Pr.Loaded(q, bs, n, y, top, two, ms, v)) -> {two == Nat.double(top) : Nat}:
  match q h:
    case Ss.Fix{_, _, _, _, _} Tuple{_, Tuple{_, Tuple{Tuple{+e, _}, _}}}:
      e

def facts.of(g: N.Prog, +q: Ss.Fix, +l: Nat, +e: Ss.Call, +w: Nt.Wd, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, a: N.Prog.calls(g, l, e, w, z, v, cs, s), b: Tu.Prog.has(g, q, v)) -> Facts(g, e, z):
  match g a b:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} +a +b:
      (double.of(q, bs, n, y, top, two, ms, v, b), call.of(n, ms, top, l, e, w, z, v, cs, s, a))

def stands(+g: N.Prog, +q: Ss.Fix, +l: Nat, +e: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +en: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, h: Tu.Stands(g, q, l, e, z, v, cs, s, p, en, zs, ws, o)) -> Facts(g, e, z):
  match h:
    case Tuple{+w, Tuple{_, Tuple{Tuple{+a, _}, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+b, _}}}}}}}}:
      facts.of(g, q, l, e, w, z, v, cs, s, a, b)

def here(+g: N.Prog, +q: Ss.Fix, +l: Nat, +e: Ss.Call, +w: Nt.Wd, +m: List<&2, Nt.Wd>, +s: S.Space, +zs: Gc.Tree, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, h: Mt.Here(g, q, l, Mt.Pose{e, w, m, s, zs}, z, v, cs)) -> Facts(g, e, z):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{+p, Tuple{+en, Tuple{+ws, Tuple{+o, Tuple{_, +st}}}}}}}}:
      stands(g, q, l, e, z, v, cs, s, p, en, zs, ws, o, st)

# LEMMA
def started(+n: Nat, +g: N.Prog, +q: Ss.Fix, +l: Nat, +a: Mt.Pose, +cs: S.Cells, +e: Ss.Call, +w: Nt.Wd, +m: List<&2, Nt.Wd>, +s: S.Space, +zs: Gc.Tree, +z: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), h: Mt.Next(n, g, q, l, a, cs, Mt.Pose{e, w, m, s, zs}, z, u, hs)) -> Facts(g, e, z):
  match h:
    case Tuple{_, Tuple{+k, Tuple{_, Tuple{_, Tuple{_, +r}}}}}:
      here(g, q, l, e, w, m, s, zs, z, u, S.Cells.with(cs, m), r)

# A frame is not at 0
# -------------------

def above(n: Nat, h: Gc.Le(64n, n)) -> {Nat.is_eq(n, 0n) == False{} : Bool}:
  match n:
    case 0n:
      K.ft({Nat.is_eq(0n, 0n) == False{} : Bool}, Equal.sym(Bool, False{}, True{}, h))
    case 1n+_:
      {==}

def zero.not(+f: Nat, +lo: Gc.Le(64n, f), +e: {U32.to_nat(Gr.U(f)) == f : Nat}) -> {U32.is_eq(Gr.U(f), 0) == False{} : Bool}:
  Equal.trans(Bool, U32.is_eq(Gr.U(f), 0), Nat.is_eq(U32.to_nat(Gr.U(f)), 0n), False{}, Na.eq.to(Gr.U(f), 0), (%Equal.sym(Nat, U32.to_nat(Gr.U(f)), f, e) : {Nat.is_eq(_, 0n) == False{} : Bool}; above(f, lo)))

def framed(+two: Nat, +top: Nat, +a: U32, +e: {two == Nat.double(top) : Nat}, +sm: Sw.Small(two), h: Cs.Framed(top, a)) -> {U32.is_eq(a, 0) == False{} : Bool}:
  (+bank, +q) = h
  +f = Fr.Fp(1n, top, bank)
  +w = {Bs.frame(two, top, bank, e) : Gc.And(Gc.Le(64n, f), Gc.Le(Nat.add(top, f), Ln.Halves(two)))}
  %Equal.sym(U32, a, Gr.U(f), q) : {U32.is_eq(_, 0) == False{} : Bool}
  zero.not(f, K.p2.fst(Gc.Le(64n, f), Gc.Le(Nat.add(top, f), Ln.Halves(two)), w), Bs.number(two, top, f, sm, K.p2.snd(Gc.Le(64n, f), Gc.Le(Nat.add(top, f), Ln.Halves(two)), w)))

# LEMMA
def placed(+two: Nat, +n: Lr.Nums, +top: Nat, +e: Ss.Call, z: S.Cpu, +d: {two == Nat.double(top) : Nat}, +sm: Sw.Small(two), h: Cpu.started(n, top, e, z)) -> S.Placed(z):
  match z h:
    case S.Cpu{_, +fp, _, _, _} Tuple{+f, _}:
      framed(two, top, fp, d, sm, f)
