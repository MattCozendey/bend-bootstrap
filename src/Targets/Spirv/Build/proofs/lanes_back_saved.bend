# The way back does not see what a lane saves
# ===========================================
#
# The state speaks of the buffers after the lane has saved its words (Saved of ./lanes_lane.bend), and the way back begins before that. The save writes words of control that no premise of the way back reads. Kept: what it leaves.
# LEMMA parts: the clauses of the parked place are the same on both. LEMMA idle: so is what Clean asks for.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/park_among.bend as Am
import ../../Machine/proofs/park_away.bend as Aw
import ../../Machine/proofs/park_back.bend as Bk
import ../../Machine/proofs/park_home.bend as Ho
import ../../Machine/proofs/park_kept.bend as Pt
import ../../Machine/proofs/park_out.bend as Po
import ../../Machine/proofs/park_pass.bend as Pp
import ../../Machine/proofs/park_regs.bend as Re
import ../../Machine/proofs/park_round.bend as Ro
import ../../Machine/proofs/park_rows.bend as Pr
import ../../Machine/proofs/park_show.bend as Sw
import ../../Machine/proofs/park_top.bend as Tq
import ../../Machine/proofs/park_turn.bend as Tu
import ../../Machine/proofs/park_twin.bend as Tw
import ../../Machine/proofs/park_whole.bend as Pk
import ../../Machine/proofs/park_words.bend as Pw
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Machine/proofs/passes_step.bend as Ps
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Machine/proofs/stores.bend as St
import ../../Link/proofs/rel.bend as Lr
import ../../Code/impl.bend as Cd
import ./lanes_state.bend as S
import ./lanes_jumps.bend as J
import ./lanes_show.bend as Shw
import ./lanes_watch.bend as Wa
import ./lanes_note_law.bend as Nl
import ./lanes_stack.bend as Sk
import ./lanes_clean_code.bend as Cc
import ./lanes_atop.bend as At
import ./lanes_back_last.bend as La
import ./lanes_back_clean.bend as Cn
import ./lanes_back_place.bend as Bp
import ./lanes_enter_control.bend as Ec
import ./lanes_top.bend as Tp
import ./lanes_steps.bend as T
import ./lanes_now.bend as Nw
import ./lanes_places.bend as Pl
import ./lanes_words.bend as Lw
import ./lanes_holds.bend as H
import ./lanes_apart.bend as A
import ./lanes_sees.bend as Se
import ./lanes_topped.bend as Td2
import ./lanes_back_memory.bend as Bm
import ./lanes_waiting.bend as Wt
import ./lanes_back_top.bend as Tb
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../Link/proofs/state.bend as Ls
import ./lanes_back_waits.bend as Bw
import ./lanes_looks.bend as Lk
import ../../../../Shared/proofs/double.bend as D0
import ../../../../Shared/proofs/numop.bend as Q
import ./lanes_back_arrives.bend as Av
import ./lanes_kept.bend as Ke
import ../../Machine/proofs/slice.bend as Sc
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/rel.bend as Rl
import ../../tuning.bend as Tune
import ../../Shader/proofs/code.bend as C
import ./lanes_park_slice.bend as Pls
import ./lanes_place_slice.bend as Hs
import ./lanes_back_state.bend as Bs
import ./lanes_back_whole.bend as Wh
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Machine/proofs/learn_step.bend as Ls9
import ./lanes_learns.bend as Ln
import ./lanes_back_from.bend as Bf

def MU() -> Data:
  Maybe<&2, U32>

def Eq0(+v: Mm.Buffers, +w: Mm.Buffers, +i: U32) -> Data:
  {Me.Read(w, 0, i) == Me.Read(v, 0, i) : MU()}

def Eqs(js: List<&2, U32>, +v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  match js:
    case Nil{}:
      Unit
    case Con{+i, rest}:
      Gc.And(Eq0(v, w, i), Eqs(rest, v, w))

# the words of control that Clean and the lists ask for
def Asked() -> List<&2, U32>:
  [17, 19, 21, 25, 28, 29, 30, 31, 40, 41, 42, 43, 44, 45, 50, 51, 54, 55]

# v: the buffers after the save, w: those before it
def Kept(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(Sc.Buffer.same(v, w, 1), Gc.And(Eq0(v, w, U32.add(Gr.U(Sl.Slice.links(two)), G.At.park())), Eqs(Asked(), v, w)))

def read1(+v: Mm.Buffers, +w: Mm.Buffers, +i: U32, e: Sc.Buffer.same(v, w, 1)) -> {Me.Read(w, 1, i) == Me.Read(v, 1, i) : MU()}:
  Equal.sym(MU(), Me.Read(v, 1, i), Me.Read(w, 1, i), Equal.cong(Maybe<&2, Mm.Buffer>, MU(), d => W.Read.at(d, i), Mm.Buffers.at(v, 1), Mm.Buffers.at(w, 1), e))

def says1(+v: Mm.Buffers, +w: Mm.Buffers, +i: U32, +x: U32, +e: Sc.Buffer.same(v, w, 1), h: {Me.Read(v, 1, i) == Some{x} : MU()}) -> {Me.Read(w, 1, i) == Some{x} : MU()}:
  Equal.trans(MU(), Me.Read(w, 1, i), Me.Read(v, 1, i), Some{x}, read1(v, w, i, e), h)

def says0(+v: Mm.Buffers, +w: Mm.Buffers, +i: U32, +x: U32, +e: Eq0(v, w, i), h: {Me.Read(v, 0, i) == Some{x} : MU()}) -> {Me.Read(w, 0, i) == Some{x} : MU()}:
  Equal.trans(MU(), Me.Read(w, 0, i), Me.Read(v, 0, i), Some{x}, e, h)

def words1(n: Nat, +u: Mm.Buffers, +b: U32, +i: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +j: Nat, +e: Sc.Buffer.same(v, w, 1), h: S.Words.both(n, u, b, i, v, 1, j)) -> S.Words.both(n, u, b, i, w, 1, j):
  match n h:
    case 0n _:
      Unit{}
    case 1n+(+k) Tuple{x, more}:
      (Equal.trans(MU(), Me.Read(u, b, Gr.U(Nat.add(i, k))), Me.Read(v, 1, Gr.U(Nat.add(j, k))), Me.Read(w, 1, Gr.U(Nat.add(j, k))), x, Equal.sym(MU(), Me.Read(w, 1, Gr.U(Nat.add(j, k))), Me.Read(v, 1, Gr.U(Nat.add(j, k))), read1(v, w, Gr.U(Nat.add(j, k)), e))), words1(k, u, b, i, v, w, j, e, more))

# The parked place
# ----------------

def parked(+ps: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +a: Nat, x: S.Cpu, +u: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +e: Sc.Buffer.same(v, w, 1), h: S.Parked.at(S.Prog{ps, n, y, top, two}, a, x, u, v)) -> S.Parked.at(S.Prog{ps, n, y, top, two}, a, x, u, w):
  match x h:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} Tuple{a1, Tuple{a2, Tuple{h1, Tuple{h2, Tuple{h3, Tuple{h4, z}}}}}}:
      +at = Nat.add(a, two)
      (words1(Nat.double(two), u, 0, Nat.add(128n, Nat.double(two)), v, w, Nat.double(a), e, a1), (words1(16n, u, 0, Nat.add(Sl.Slice.links(two), 64n), v, w, Nat.double(at), e, a2),
        (says1(v, w, U32.add(Ls.At(at), 36), fp, e, h1), (says1(v, w, U32.add(Ls.At(at), 37), alt, e, h2), (says1(v, w, U32.add(Ls.At(at), 38), acc, e, h3), (says1(v, w, U32.add(Ls.At(at), 39), pc, e, h4), z))))))

def four(+two: Nat, +a: Nat, +k: Nat, +rs: U32, +v: Mm.Buffers, +w: Mm.Buffers, +e: Sc.Buffer.same(v, w, 1), h: Bp.Four(two, a, k, rs, v)) -> Bp.Four(two, a, k, rs, w):
  (h1, (h2, (h3, h4))) = h
  +at = Nat.add(a, two)
  (says1(v, w, U32.add(Ls.At(at), 32), Gr.U(k), e, h1), (says1(v, w, U32.add(Ls.At(at), 33), Gr.U(k), e, h2), (says1(v, w, U32.add(Ls.At(at), 34), Gr.U(k), e, h3), says1(v, w, U32.add(Ls.At(at), 35), rs, e, h4))))

# LEMMA parts
def parts(+ps: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +es: List<&2, S.Entry>, +gs: S.Frames(), +id: Nat, +cs: S.Cells, +s: S.Space, +v: Mm.Buffers, +v2: Mm.Buffers, +a: Nat, +x: S.Cpu, +u: Mm.Buffers, +m: H.Mem(), +ks: H.Spots(), +rs: U32, +w: Mm.Buffers, +wd: Nt.Wd, +deep: Nat, k: Kept(two, v, v2), h: Bf.Parts(ps, n, y, top, two, ms, es, gs, id, cs, s, v, a, x, u, m, ks, rs, w, wd, deep)) ->
  Bf.Parts(ps, n, y, top, two, ms, es, gs, id, cs, s, v2, a, x, u, m, ks, rs, w, wd, deep):
  (+e, (+l, _)) = k
  (((l1, nh), (pk, fo)), ((li, (h1, h2)), rest)) = h
  (((says0(v, v2, U32.add(Gr.U(Sl.Slice.links(two)), G.At.park()), S.Bytes(a), l, l1), nh), (parked(ps, n, y, top, two, a, x, u, v, v2, e, pk), four(two, a, 1n+Bw.Len(es), rs, v, v2, e, fo))),
    ((words1(16n, u, 1, Nat.double(S.Space.watch(s, 0n)), v, v2, Nat.add(Nat.double(Nat.add(a, two)), 16n), e, li), (says1(v, v2, U32.add(Ls.At(Nat.sub(S.Space.watch(s, 0n), 1n)), 1), 0, e, h1), says1(v, v2, U32.add(Ls.At(S.Space.watch(s, 958n)), 1), 0, e, h2))), rest))

# The registers
# -------------

def adr(+v: Mm.Buffers, +w: Mm.Buffers, +i: Nat, +a: Nat, +e: Eq0(v, w, Ls.At(i)), +f: Eq0(v, w, U32.add(Ls.At(i), 1)), h: Cc.Adr(v, i, a)) -> Cc.Adr(w, i, a):
  (x, y) = h
  (says0(v, w, Ls.At(i), Cd.Low8(a), e, x), says0(v, w, U32.add(Ls.At(i), 1), 0, f, y))

# LEMMA idle
def idle(+two: Nat, +n: Lr.Nums, +v: Mm.Buffers, +w: Mm.Buffers, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +end: Nat, +next: Nt.Wd, k: Kept(two, v, w), h: Cc.Idle(n, v, start, lim, base, old, end, next)) -> Cc.Idle(n, w, start, lim, base, old, end, next):
  (_, (_, (+e17, (+e19, (+e21, (+e25, (+e28, (+e29, (+e30, (+e31, (+e40, (+e41, (+e42, (+e43, (+e44, (+e45, (+e50, (+e51, (+e54, (+e55, _)))))))))))))))))))) = k
  ((a1, (a2, (a3, (a4, a5)))), (nx, (ze, (h17, (h19, (h21, h25)))))) = h
  ((adr(v, w, 20n, start, e40, e41, a1), (adr(v, w, 25n, lim, e50, e51, a2), (adr(v, w, 27n, base, e54, e55, a3), (adr(v, w, 21n, old, e42, e43, a4), adr(v, w, 14n, end, e28, e29, a5))))),
    (Cc.has.kept(n, next, v, w, 15n, e30, e31, nx), (Cc.has.kept(n, Nt.Wd.num{0n}, v, w, 22n, e44, e45, ze), (says0(v, w, 17, 0, e17, h17), (says0(v, w, 19, 0, e19, h19), (says0(v, w, 21, 0, e21, h21), says0(v, w, 25, 0, e25, h25)))))))
