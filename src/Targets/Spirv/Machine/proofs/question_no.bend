import Base
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/impl.bend as Sh
import ../impl.bend as Ma
import ../group.bend as G
import ./lets.bend as L
import ./areas.bend as A
import ./areas_eval.bend as V
import ./areas_run.bend as R
import ./areas_then.bend as T

# A question with the answer no changes nothing
# ===============================================

# a question before the code d, and one at the end
def step(+t: Sh.Exp, +c: Sh.Code, +d: Sh.Code, +n: U32, +us: V.Facts(), +vs: List<&2, U32>, +fs: V.Facts(), +ps: V.Cells(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, +v: A.Val, +r: L.Room(vs), +fi: A.Areas.fine(rs), +su: R.Sure(us, vs, fs, ps, bs, rs, s), +h: {V.Sx(t, us, fs, ps, rs) == Some{v} : Maybe<&2, A.Val>}, +hq: {U32.is_ne(A.Real(v, rs), 0) == False{} : Bool}) ->
    {R.Run(G.Seq(G.When(t, c), d), n, us, vs, bs, rs) == R.Run(d, n, us, vs, bs, rs) : Maybe<&2, Me.St>}:
  Equal.trans(Maybe<&2, Me.St>, R.Run(G.Seq(G.When(t, c), d), n, us, vs, bs, rs), T.Goes(R.Run(Bool.pick(Sh.Code, U32.is_ne(A.Real(v, rs), 0), c, Ma.End()), n, us, vs, bs, rs), d, n), R.Run(d, n, us, vs, bs, rs),
    (%T.ask(t, c, Ma.End(), n, us, vs, fs, ps, bs, rs, s, v, r, fi, su, h) : {R.Run(G.Seq(G.When(t, c), d), n, us, vs, bs, rs) == T.Goes(_, d, n) : Maybe<&2, Me.St>}; {==}),
    (%Equal.sym(Bool, U32.is_ne(A.Real(v, rs), 0), False{}, hq) : {T.Goes(R.Run(Bool.pick(Sh.Code, _, c, Ma.End()), n, us, vs, bs, rs), d, n) == R.Run(d, n, us, vs, bs, rs) : Maybe<&2, Me.St>}; {==}))

def last(+t: Sh.Exp, +c: Sh.Code, +n: U32, +us: V.Facts(), +vs: List<&2, U32>, +fs: V.Facts(), +ps: V.Cells(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, +v: A.Val, +r: L.Room(vs), +fi: A.Areas.fine(rs), +su: R.Sure(us, vs, fs, ps, bs, rs, s), +h: {V.Sx(t, us, fs, ps, rs) == Some{v} : Maybe<&2, A.Val>}, +hq: {U32.is_ne(A.Real(v, rs), 0) == False{} : Bool}) ->
    {R.Run(G.When(t, c), n, us, vs, bs, rs) == R.Run(Ma.End(), n, us, vs, bs, rs) : Maybe<&2, Me.St>}:
  Equal.trans(Maybe<&2, Me.St>, R.Run(G.When(t, c), n, us, vs, bs, rs), R.Run(Bool.pick(Sh.Code, U32.is_ne(A.Real(v, rs), 0), c, Ma.End()), n, us, vs, bs, rs), R.Run(Ma.End(), n, us, vs, bs, rs), T.ask(t, c, Ma.End(), n, us, vs, fs, ps, bs, rs, s, v, r, fi, su, h),
    (%Equal.sym(Bool, U32.is_ne(A.Real(v, rs), 0), False{}, hq) : {R.Run(Bool.pick(Sh.Code, _, c, Ma.End()), n, us, vs, bs, rs) == R.Run(Ma.End(), n, us, vs, bs, rs) : Maybe<&2, Me.St>}; {==}))
