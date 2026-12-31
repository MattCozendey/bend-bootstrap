# From the parked place in the state to a lane that waits
# =======================================================
#
# N.Root.parks says what lies in the parked place. LEMMA parts: its clauses, in the form that `returning` of ./lanes_back_place.bend and `seen` of ./lanes_back_state.bend take.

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

# what the clauses give. a: the place, x: the machine that was parked, u: the buffers of the lane then, m, ks: its memory and the shown cells that it may see, rs: which offers have their value, w: the buffers behind its jump
def Parts(+ps: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +es: List<&2, S.Entry>, +gs: S.Frames(), +id: Nat, +cs: S.Cells, +s: S.Space, +v: Mm.Buffers, +a: Nat, +x: S.Cpu, +u: Mm.Buffers, +m: H.Mem(), +ks: H.Spots(), +rs: U32, +w: Mm.Buffers, +wd: Nt.Wd, +deep: Nat) -> Data:
  +k = {1n+Bw.Len(es) : Nat}
  Gc.And(Gc.And(Gc.And(S.Link.is(v, two, G.At.park(), S.Bytes(a)), Gc.Spots.has(Nw.Cells.notes(cs), a, Nat.add(24n, two))), Gc.And(S.Parked.at(S.Prog{ps, n, y, top, two}, a, x, u, v), Bp.Four(two, a, k, rs, v))),
    Gc.And(Gc.And(S.Words.both(16n, u, 1, Nat.double(S.Space.watch(s, 0n)), v, 1, Nat.add(Nat.double(Nat.add(a, two)), 16n)), Gc.And({Me.Read(v, 1, U32.add(Ls.At(Nat.sub(S.Space.watch(s, 0n), 1n)), 1)) == Some{0} : Maybe<&2, U32>}, {Me.Read(v, 1, U32.add(Ls.At(S.Space.watch(s, 958n)), 1)) == Some{0} : Maybe<&2, U32>})),
      Gc.And(Gc.And(Gc.Le(k, 8n), Nw.Waits.at(u, two, None{}, es, id)), Gc.And(Se.Lane.memory(ks, cs, m), Gc.And(Lw.Words(m, n, ms, w, 1, 0n), Nw.Watched.at(Bw.Frames(es, gs), m, S.Space.lay(Nw.Space.clean(s)), ks, S.Space.watch(Nw.Space.clean(s), 0n), wd, deep))))))

def Found(+ps: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +es: List<&2, S.Entry>, +gs: S.Frames(), +id: Nat, +cs: S.Cells, +s: S.Space, +v: Mm.Buffers) -> Data:
  Hp.Ex(Nat, a => Hp.Ex(S.Cpu, x => Hp.Ex(Mm.Buffers, u => Hp.Ex(H.Mem(), m => Hp.Ex(H.Spots(), ks => Hp.Ex(U32, rs => Hp.Ex(Mm.Buffers, w => Hp.Ex(Nt.Wd, wd => Hp.Ex(Nat, deep => Parts(ps, n, y, top, two, ms, es, gs, id, cs, s, v, a, x, u, m, ks, rs, w, wd, deep))))))))))

# all words of the memory are in the buffers behind the jump
def words.of(+n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +c: Ss.Call, +k: Nt.Wd, z: S.Cpu, +w: Mm.Buffers, +m: H.Mem(), +ks: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, h: Nw.Call.at(n, ms, top, 0n, c, k, z, w, S.Cells{m, ks, notes, ss}, s)) -> Lw.Words(m, n, ms, w, 1, 0n):
  match z h:
    case S.Cpu{_, _, _, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{x, _}}}}}}}}}:
      x

def watch.of(+c: Ss.Call, +k: Nt.Wd, +es: List<&2, S.Entry>, +gs: S.Frames(), +m: H.Mem(), +ks: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, h: Nw.Waits.words(None{}, c, k, es, gs, S.Cells{m, ks, notes, ss}, s)) -> Nw.Watched.at(Bw.Frames(es, gs), m, S.Space.lay(s), ks, S.Space.watch(s, 0n), k, List.length(&2, Fl.Frame, S.Call.frames(c))):
  (_, x) = h
  x

# LEMMA parts
def parts(+ps: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +es: List<&2, S.Entry>, +r: Nc.Beside, +fs: S.Frames(), +id: Nat, +said: List<&2, Nat>, +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +v: Mm.Buffers, h: Nw.Root.parks(Nw.Prog{ps, n, y, top, two, ms}, es, r, fs, id, said, S.Cells{m0, shown, notes, ss}, s, v)) ->
  Found(ps, n, y, top, two, ms, es, Nc.Beside.frames(r, fs), id, S.Cells{m0, shown, notes, ss}, s, v):
  match h:
    case Tuple{+a, Tuple{+x, Tuple{+u, Tuple{+m, Tuple{+ks, Tuple{+rs, Tuple{l1, Tuple{_, Tuple{Tuple{nh, _}, Tuple{pk, Tuple{Tuple{n1, Tuple{n2, Tuple{n3, Tuple{n4, Tuple{li, hi}}}}}, Tuple{Tuple{l8, Tuple{_, wa}}, Tuple{Tuple{lm, _}, Tuple{+c, Tuple{+z, Tuple{+w, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+k, Tuple{ca, ww}}}}}}}}}}}}}}}}}}}}}}:
      (a, (x, (u, (m, (ks, (rs, (w, (k, (List.length(&2, Fl.Frame, S.Call.frames(c)), (((l1, nh), (pk, (n1, (n2, (n3, n4))))), ((li, hi), ((l8, wa), (lm, (words.of(n, ms, top, c, k, z, w, m, ks, notes, ss, Nw.Space.clean(s), ca), watch.of(c, k, es, Nc.Beside.frames(r, fs), m, ks, notes, ss, Nw.Space.clean(s), ww)))))))))))))))
