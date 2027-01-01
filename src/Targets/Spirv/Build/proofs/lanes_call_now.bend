# lanes: a lane that is at its call now
# =====================================
#
# N.Lane.goes for a lane that made no turn yet in its call, and noted no frame since: for each kind of turn that ends at a call, and for a turn that shows. u: the buffers at the call, v: after the lane saved its words.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/writes.bend as W
import ../../Link/proofs/rel.bend as Lr
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_words.bend as Lw
import ./lanes_holds.bend as H
import ./lanes_sees.bend as Se
import ./lanes_next_call.bend as Nc

# the variables that a walk starts with say where the machine is
def vars(x: S.Cpu, +two: U32) -> S.Vars.cpu(S.Cpu.vars(x, two), x):
  match x:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc}:
      ({==}, ({==}, ({==}, ({==}, {==}))))

def Behind(+two: Nat, +u: Mm.Buffers, +v: Mm.Buffers) -> Data:
  S.Words.both(Nat.sub(Sl.Slice.links(two), 16n), u, 0, 16n, v, 0, 16n)

# LAW. The save leaves the memory, the arrays and the code (e1, e2, e3), the machine from its registers on (cb) and what is left of a scan (sc)
def goes(+bs: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +u: Mm.Buffers, +v: Mm.Buffers, +x: S.Cpu, +k: Nt.Wd, +z: U32,
  a: N.Call.at(n, ms, top, l, c, k, x, u, S.Cells{m, shown, notes, ss}, s), sz: {W.Size(u, 1) == Some{z} : Maybe<&2, U32>}, cp: Se.Cap.now(l, s, u, two), md: Se.Mode.goes(l, u, v, two), +e1: Sc.Buffer.same(u, v, 1), +e2: Sc.Buffer.same(u, v, 2), e3: Sc.Buffer.same(u, v, 3), cb: Behind(two, u, v), sc: N.Scan.same(u, v, two),
  q: N.Calls.in(u, two), d: S.Cpu.stands(x, v), d0: N.Status.now(l, two, u, v), d1: N.Arrays.none(l, u), fa: N.Helper.far(l, y, u, shown, s), +w: N.Task.words(own, c, k, es, Nil{}, Nil{}, v, two, S.Cells{m, shown, notes, ss}, s)) ->
  N.Lane.goes(N.Prog{bs, n, y, top, two, ms}, l, own, c, es, S.Cells{m, shown, notes, ss}, s, v):
  +cs = {S.Cells{m, shown, notes, ss} : S.Cells}
  (x, (x, (u, (u, (m, (shown, (0n, (Nil{}, (k, (False{}, (False{}, (Inl{{==}}, (((q, fa), a), (({==}, ({==}, (vars(x, Gr.U(two)), {==}))), ((d, ((d0, Inl{{==}}), d1)), (Nil{}, (Nil{}, (u, (Unit{}, ((Nil{}, {==}), (({==}, Nc.room(S.Cells{m, shown, notes, ss}, own, c, k, es, Nil{}, v, two, m, shown, s, w)),
    ((Se.held.moved(l, y, shown, cs, s, m, u, u, v, two, e1, e2, e3, _ => cb, md, Se.held.refl(l, y, cs, s, u, two, z, sz, cp)), sc), w))))))))))))))))))))))

# the lane reads 0 in place of the arrays at its call, as Call.at says
def arrays(l: Nat, +n: Lr.Nums, +v: Mm.Buffers, +m: H.Mem(), +s: S.Space, h: S.Arrays.at(l, n, v, m, s)) -> N.Arrays.none(l, v):
  match l h:
    case 0n _:
      Unit{}
    case 1n+_ Tuple{z, _}:
      z
