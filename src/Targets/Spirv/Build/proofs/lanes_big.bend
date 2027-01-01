# The memory has a page
# =====================
#
# At a call of the first lane the memory has one page at least: its old space starts behind the words of the layout. A turn and a bulk turn keep the sizes of the buffers, and the host makes none smaller (Pages.known of ./lanes_now.bend).
# So it has a page on the whole way from there. lanes_next_turn.bend hands this on with the end of a run: what the machine does behind the run reads the first words of the memory.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/u32.bend as Uw
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/lane_regs.bend as R
import ../../../../Compiler/Runtime/proofs/lane_room.bend as Lm
import ../../../../Compiler/Runtime/proofs/lane_collect.bend as Lc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/boot.bend as Bt
import ../../Link/proofs/grow.bend as Gw
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_block.bend as Bl
import ./lanes_watch.bend as Wa
import ./lanes_home_cells.bend as Hc
import ./lanes_enter_again.bend as Ea
import ./lanes_turns.bend as Tu
import ./lanes_track.bend as Tr
import ./lanes_meets.bend as Mt
import ./lanes_follow_keeps.bend as Fk
import ./lanes_scan_state.bend as Sc

def Mu() -> Data:
  Maybe<&2, U32>

def Big(+u: Mm.Buffers) -> Data:
  Hp.Ex(Nat, p => Gc.And(Wa.Fits16(p), Gc.And(Gc.Le(1n, p), {W.Size(u, 1) == Some{U32.mul(U32.from_nat(p), 16384)} : Mu()})))

# only the first lane says so
def Root(l: Nat, +u: Mm.Buffers) -> Data:
  match l:
    case 0n:
      Big(u)
    case 1n+_:
      Unit

def sized(+v: Mm.Buffers, +u: Mm.Buffers, +e: {W.Size(u, 1) == W.Size(v, 1) : Mu()}, h: Big(v)) -> Big(u):
  match h:
    case Tuple{+p, Tuple{f, Tuple{l, +s}}}:
      (p, (f, (l, Equal.trans(Mu(), W.Size(u, 1), W.Size(v, 1), Some{U32.mul(U32.from_nat(p), 16384)}, e, s))))

# The host
# --------

def same(+p: Nat, +q: U32, +f: Wa.Fits16(p), +l: {U32.is_lt(q, 65536) == True{} : Bool}, +e: {U32.mul(U32.from_nat(p), 16384) == U32.mul(q, 16384) : U32}) -> {U32.to_nat(q) == p : Nat}:
  +f2 = Bt.u32.lt_most.fits16(q, l)
  +e1 = {(%Na.from.to(q) : {U32.div(U32.mul(_, 16384), 16384) == _ : U32}; Gw.div.mul.page(U32.to_nat(q), f2)) : {U32.div(U32.mul(q, 16384), 16384) == q : U32}}
  +e2 = {Equal.trans(U32, q, U32.div(U32.mul(q, 16384), 16384), U32.from_nat(p), Equal.sym(U32, U32.div(U32.mul(q, 16384), 16384), q, e1), (%e : {U32.div(_, 16384) == U32.from_nat(p) : U32}; Gw.div.mul.page(p, f))) : {q == U32.from_nat(p) : U32}}
  Equal.trans(Nat, U32.to_nat(q), U32.to_nat(U32.from_nat(p)), p, Equal.cong(U32, Nat, x => U32.to_nat(x), q, U32.from_nat(p), e2), Uw.to.from(p, Fn.small(Nm.n16(), p, {==}, f)))

def host.at(+v: Mm.Buffers, +w: Mm.Buffers, h: N.Pages.known(v, w), b: Big(v)) -> Big(w):
  match h b:
    case Tuple{+p0, Tuple{+q0, Tuple{Tuple{Tuple{+l0, +s0}, Tuple{+l1, +s1}}, Tuple{+le, _}}}} Tuple{+p, Tuple{+f, Tuple{+o, +s}}}:
      +e = {K.some.inj(U32, U32.mul(U32.from_nat(p), 16384), U32.mul(p0, 16384), Equal.trans(Mu(), Some{U32.mul(U32.from_nat(p), 16384)}, W.Size(v, 1), Some{U32.mul(p0, 16384)}, Equal.sym(Mu(), W.Size(v, 1), Some{U32.mul(U32.from_nat(p), 16384)}, s), s0)) : {U32.mul(U32.from_nat(p), 16384) == U32.mul(p0, 16384) : U32}}
      +ep = {same(p, p0, f, l0, e) : {U32.to_nat(p0) == p : Nat}}
      (U32.to_nat(q0), (Bt.u32.lt_most.fits16(q0, l1), (K.le.trans(1n, U32.to_nat(p0), U32.to_nat(q0), (%Equal.sym(Nat, U32.to_nat(p0), p, ep) : Gc.Le(1n, _); o), Q.le.nat(p0, q0, le)),
        (%Equal.sym(U32, U32.from_nat(U32.to_nat(q0)), q0, Na.from.to(q0)) : {W.Size(w, 1) == Some{U32.mul(_, 16384)} : Mu()}; s1))))

def host(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, h: N.Break.puts(v, w, two), b: Big(v)) -> Big(w):
  match h:
    case Tuple{Tuple{_, Tuple{_, Tuple{Tuple{_, k}, _}}}, _}:
      host.at(v, w, k, b)

# The way
# -------

def step(a: Tr.Act, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), h: Tr.Step(a, two, d, v, d2, u, gs), b: Big(v)) -> Big(u):
  match a h:
    case Tr.Act.turn{} Tuple{+vs, Tuple{+ws, Tuple{_, Tuple{Tuple{_, +run}, _}}}}:
      sized(v, u, Fk.run.size(vs, v, ws, u, run, 1), b)
    case Tr.Act.bulk{_, _} Tuple{_, Tuple{+vs, Tuple{+ws, Tuple{_, Tuple{+k, _}}}}}:
      sized(v, u, Sc.size(two, vs, v, ws, u, 1, k), b)
    case Tr.Act.host{_} Tuple{_, k}:
      host(two, v, u, k, b)

# LEMMA
def track(as: Tr.Acts(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), h: Tr.Track(as, two, d, v, d2, w, hs), b: Big(v)) -> Big(w):
  match as h:
    case Nil{} Tuple{_, Tuple{+e, _}}:
      %Equal.sym(Mm.Buffers, w, v, e) : Big(_)
      b
    case Con{+a, +rest} Tuple{+d1, Tuple{+u, Tuple{+gs, Tuple{+ks, Tuple{s, Tuple{_, t}}}}}}:
      track(rest, two, d1, u, d2, w, ks, t, step(a, two, d, v, d1, u, gs, s, b))

def root(l: Nat, +as: Tr.Acts(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), h: Tr.Track(as, two, d, v, d2, w, hs), b: Root(l, v)) -> Root(l, w):
  match l b:
    case 0n b:
      track(as, two, d, v, d2, w, hs, h, b)
    case 1n+_ _:
      Unit{}

# At a call
# ---------

def old.end(+y: Rt.Layout, +q: R.Places, r: Gc.Regs, +new: Bl.Spots(), +old: Bl.Spots(), h: Lc.Fits(y, q, r, new, old)) -> Gc.Le(Lm.Old(q), Gc.Regs.end(r)):
  match r h:
    case Gc.Regs{+hp, +l, +from, +to, +top, _, +end, _} Inl{Tuple{_, Tuple{_, Tuple{_, Tuple{ag, +te}}}}}:
      K.le.trans(Lm.Old(q), top, end, Ea.aged(from, to, old, Lm.Old(q), top, ag), te)
    case Gc.Regs{+hp, +l, +from, +to, +top, _, +end, _} Inr{Tuple{_, Tuple{_, Tuple{+ol, Tuple{_, Tuple{_, Tuple{_, Tuple{+le, _}}}}}}}}:
      K.le.trans(Lm.Old(q), l, end, ol, K.le.trans(l, Nat.add(Rt.Layout.spare(y), l), end, K.le.right(Rt.Layout.spare(y), l), le))

def Regs.of(s: S.Space) -> Gc.Regs:
  match s:
    case S.Space{_, _, _, _, r, _}:
      r

def end.one(x: Ss.Fix, p: Bl.Where, +m: Bl.Words(), s: S.Space, +e: Hp.Eng, +zs: Gc.Tree, h: Bl.Lane.tight(x, p, Bl.Space.here(s, m, e), zs)) -> Gc.Le(1n, Gc.Regs.end(Regs.of(s))):
  match x p s h:
    case Ss.Fix{+y, +lq, +max, _, _} Bl.Where{+q, +us, +ks, +w, +k, +far} S.Space{_, _, _, _, +r, S.Lay{+new, +old}} Tuple{Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{_, Tuple{_, +le}}}, _}}}, Tuple{Tuple{_, Tuple{_, Tuple{+f, _}}}, _}}:
      K.le.trans(1n, 1n+Rt.Layout.start(y), Gc.Regs.end(r), K.le.add(1n, Rt.Layout.start(y)), K.le.trans(1n+Rt.Layout.start(y), Lm.Old(q), Gc.Regs.end(r), le, old.end(y, q, r, new, old, f)))

def some(p: Nat, +o: Gc.Le(1n, Nat.mul(p, Nt.Page.words()))) -> Gc.Le(1n, p):
  match p:
    case 0n:
      o
    case 1n+(+k):
      K.le.add(1n, k)

def counted(+n: Lr.Nums, +v: Mm.Buffers, +m: Bl.Words(), s: S.Space, +o: Gc.Le(1n, Gc.Regs.end(Regs.of(s))), h: S.Arrays.at(0n, n, v, m, s)) -> Big(v):
  match s o h:
    case S.Space{_, _, _, _, +r, _} +o Tuple{_, Tuple{+p, Tuple{+e, Tuple{+q, Tuple{+le, Tuple{+lt, Tuple{+sz, _}}}}}}}:
      (q, (Hc.fits16(q, lt), (K.le.trans(1n, p, q, some(p, (%e : Gc.Le(1n, _); o)), le), sz)))

def arrays(g: N.Prog, +c: Ss.Call, +k: Nt.Wd, z: S.Cpu, +v: Mm.Buffers, cs: S.Cells, +s: S.Space, +o: Gc.Le(1n, Gc.Regs.end(Regs.of(s))), h: N.Prog.calls(g, 0n, c, k, z, v, cs, s)) -> Big(v):
  match g z cs h:
    case N.Prog{_, +n, _, _, _, _} S.Cpu{_, _, _, _, _} S.Cells{+m, _, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{a, _}}}}}}}}}}}}:
      counted(n, v, m, s, o, a)

def stood(+g: N.Prog, +x: Ss.Fix, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, h: Tu.Stands(g, x, 0n, c, z, v, cs, s, p, e, zs, ws, o)) -> Big(v):
  match h:
    case Tuple{+w, Tuple{_, Tuple{Tuple{cl, _}, Tuple{_, Tuple{+t, _}}}}}:
      arrays(g, c, w, z, v, cs, s, end.one(x, p, S.Cells.mem(cs), s, e, zs, t), cl)

# LEMMA
def start(l: Nat, +g: N.Prog, +x: Ss.Fix, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, h: Tu.Stands(g, x, l, c, z, v, cs, s, p, e, zs, ws, o)) -> Root(l, v):
  match l h:
    case 0n h:
      stood(g, x, c, z, v, cs, s, p, e, zs, ws, o, h)
    case 1n+_ _:
      Unit{}

def here(l: Nat, +g: N.Prog, +x: Ss.Fix, c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, h: Mt.Here(g, x, l, c, z, v, cs)) -> Root(l, v):
  match c h:
    case Mt.Pose{+d, +w, +m, +s, +zs} Tuple{_, Tuple{_, Tuple{_, Tuple{+p, Tuple{+e, Tuple{+ws, Tuple{+o, Tuple{_, sd}}}}}}}}:
      start(l, g, x, d, z, v, cs, s, p, e, zs, ws, o, sd)
