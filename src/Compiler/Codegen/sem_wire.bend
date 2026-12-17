# compiler: wiring of the codegen body proofs into runs_as_eval's cg.bodies.ok
# ============================================================================
#
# runs_as_eval's cg.bodies.ok is wr.bodies.ok: the body premise of sem_loop's
# sl.dispatch.ok, from sem_body's sb.bodies.ok. The routine premises come from
# sem_wire_vm.

import Base
import ../../Book/impl.bend as Bk
import ../Cir/impl.bend as Cr
import ../Machine/impl.bend as Mc
import ../Machine/image/spec.bend as I
import ./impl.bend as Cg
import ./spec.bend as CgS
import ./sem_image.bend as Img
import ./sem_loop.bend as SL
import ./sem_wire_vm.bend as SWV
import ./sem_body.bend as SBd
# fill-only files (fills of sem_expr laws) that nothing else imports
import ./sem_expr_ops3.bend as SEO3

# =============================================================================
# The body premise of sl.dispatch.ok (runs_as_eval's cg.bodies.ok)
# =============================================================================

# Statement: cg.bodies.ok's, with CgMeta/CgExtra unfolded (runs_as_eval imports
# this file), plus the premises of cg.dispatch.ok (rd, small, s).
# Fill: SBd.sb.bodies.ok(p, ds, i, m, k, len, pg, lim, first, rd, small, s) once agent tree posts it
# (with SWV.wr.* routine kits as arguments if it takes them as premises).
def wr.bodies.ok(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>,
  +m: U32, +k: U32, +len: U32, +pg: U32, +lim: U32, +first: U32,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +s: {I.Start(CgS.Result.cells(Cg.Cg.compile(ds)), i, m, k, len, pg, lim, first) == True{} : Bool}
) -> SL.sl.BodyOks(I.Cx.of(ds, k, first), Img.SI.meta(ds), SL.sl.extra(ds), SL.sl.reqs(ds)):
  SBd.sb.bodies.ok(p, ds, i, m, k, len, pg, lim, first, Img.SI.meta(ds), rd, small, s)
