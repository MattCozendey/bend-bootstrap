# compiler: fills of sem_expr's se.op.emit_prim1, se.op.emit_prim2, se.op.lab, se.op.expr_fold
# ===========================================================================================

import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../../Program/impl.bend as Pg
import ../need_big.bend as N
import ../Cir/impl.bend as Cr
import ../Machine/impl.bend as Mc
import ../Machine/shared.bend as K
import ../Machine/logic/spec.bend as Lg
import ../Machine/logic/impl.bend as LgP
import ../Machine/header/spec.bend as Hs
import ../Machine/canon/spec.bend as C
import ../Machine/canon/impl.bend as CP
import ../Machine/am/spec.bend as A
import ../Machine/am/impl.bend as AP
import ../Machine/heap/spec.bend as Hp
import ../Machine/heap/count.bend as HpC
import ../Machine/heap/view.bend as HpV
import ../Machine/image/spec.bend as I
import ../Machine/image/impl.bend as IP
import ../Machine/prims/spec.bend as Pr
import ../Machine/routines/spec.bend as R
import ./impl.bend as Cg
import ./spec.bend as CS
import ./sem_spec.bend as SS
import ./sem_image.bend as Img
import ../Machine/routines/prims.bend as RP
import ./sem_expr.bend as SE

# (a local def, so that chkdefs finds this file's law fills)
def ops3.file() -> Unit:
  Unit{}

def SE.se.op.lab(x, meta, extra, nregs, ctx, nr, dst, lk, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd,
  hpre, hdst, hnm, hctx, tb, hmem):
  ?TODO

def SE.se.op.expr_fold(x, meta, extra, nregs, ctx, nr, dst, e, env_ts, f0, f1, f2, f3, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd,
  hpre, hdst, hfold, tb, hmem):
  ?TODO

def SE.se.op.emit_prim1(x, meta, extra, nregs, ctx, nr, dst, r0, hk, pid, v0, target, loop_in, s_prim, st, L, os, p_args, rs_caller, sp, fs, bd,
  h0, hep, hp, hv0, hh, hst, tb, hmem):
  ?TODO

def SE.se.op.emit_prim2(x, meta, extra, nregs, ctx, nr, dst, r0, r1, hk, pid, v0, v1, target, loop_in, s_prim, st, L, os, p_args, rs_caller, sp, fs, bd,
  h0, hep, hp, hv, hh, hst, tb, hmem):
  ?TODO
