# The module of a program for lanes, in buffer 3
# ==============================================
#
# lanes_block.bend and the walk of a lane follow the functions of a program: x is the program as Flow has it, with the new blocks of its homes, and Source.of(x) are its functions with the runtime of a lane.
# Module says that buffer 3 has these functions, linked with the numbers n and the marks ms. No turn, no end of a dispatch and no answer of the host changes buffer 3 (same), so one clause of the state is enough.
#
# This is the premise of ../../Link/proofs (ProgEnv), so all that is proven there of a function holds of this buffer: env gives the Env, and its functions are those that lanes_block.bend runs (funs).

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/lanes.bend as Rl
import ../../../../Compiler/Runtime/program.bend as Rp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/find.bend as F
import ../../../../Compiler/Select/proofs/raw_spec.bend as Raw
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/host/model.bend as Md
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/block.bend as Bl
import ../../Link/proofs/contracts.bend as Ic
import ../../Link/proofs/session.bend as Se
import ../../Link/proofs/ins.bend as I
import ./lanes_words.bend as Lw

# the functions of x, as the linker takes them
def Source.of(x: Ss.Fix) -> Rp.Source:
  match x:
    case Ss.Fix{+y, _, _, +st, +ps}:
      Rp.Source{Rl.Runtime.funs(y), Sl.Blocks.sel(st), Raw.Parts.sel(ps)}

# THE CLAUSE: buffer 3 of v has the module of x. top: how many locals a frame has
def Module(+n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +x: Ss.Fix, +v: Mm.Buffers) -> Data:
  Hp.Ex(List<&2, Nat>, ds => Ic.ProgEnv(Source.of(x), ds, top, Lw.Nums.ps(n), Lw.Nums.ls(n), ms, v))

# LEMMA: it stays as long as buffer 3 does
def same(+n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +x: Ss.Fix, +v: Mm.Buffers, +w: Mm.Buffers, +e: Bl.Same3(v, w), h: Module(n, ms, top, x, v)) -> Module(n, ms, top, x, w):
  (+ds, pe) = h
  (ds, Se.prog_env.same3(Source.of(x), ds, top, Lw.Nums.ps(n), Lw.Nums.ls(n), ms, v, w, e, pe))

# the program as ../../Link/proofs/ins.bend and the walk take it. xs, qs: the input and the replies that are there; most: how many pages a buffer may have
def Env(+n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +x: Ss.Fix, +ds: List<&2, Nat>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32) -> I.Env:
  I.Env{Source.of(x), ds, top, Lw.Nums.ps(n), Lw.Nums.ls(n), xs, qs, most, ms}

# LEMMA
def env(+n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +x: Ss.Fix, +v: Mm.Buffers, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, h: Module(n, ms, top, x, v)) -> Hp.Ex(List<&2, Nat>, ds => I.Env.pe(Env(n, ms, top, x, ds, xs, qs, most), v)):
  h

# LEMMA: its numbers are those of the words of a lane, and its functions are Lane.fs(x) of lanes_block.bend
def nums(+n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +x: Ss.Fix, +ds: List<&2, Nat>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32) -> {I.Env.n(Env(n, ms, top, x, ds, xs, qs, most)) == Lw.Marked(n, ms) : Lr.Nums}:
  {==}

def funs(+y: Rt.Layout, +lq: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +ds: List<&2, Nat>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32) ->
  {I.Env.fs(Env(n, ms, top, Ss.Fix{y, lq, max, st, ps}, ds, xs, qs, most)) == F.Prog.whole(Rl.Runtime.funs(y), st, ps) : List<&2, Nt.Fun>}:
  {==}
