import Base
import ../../../Shared/leaf.bend as Lf
import ../../../Book/impl.bend as Bk
import ../../../Theory/live.bend as Lv
import ../live.bend as L
import ./meaning.bend as Mg
import ./array.bend as Ar
import ./places.bend as P
import ./state.bend as St
import ./subst.bend as Su
import ./live_walk.bend as W
import ./live_run.bend as Lr
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Shared/proofs/nums.bend as Nu

# The law of the live check
# =========================

# us2: the array of the uses
type Lived<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: L.Lived, -Q: Data> is Data:
  Lived{
    -w2: Mg.Rows, m2: St.M, us2: Lf.Leaf<U32>, b: Bool, e: {r == L.Lived{St.st(m2), Ar.arr(U32, us2), b} : L.Lived}, ok: St.Ok<c, w2, m2>,
    la: St.Later<w, m, w2, m2>, fu: P.Uses<us2>, q: St.If<b, St.May<m2, Q>>}

def lived(-c: St.Ctx, +d: Nat, hd: Bo.True(Nat.is_le(d, Nu.n24())), -w: Mg.Rows, -m: St.M, -r: L.Lived, -Q: Data, z: W.Run<c, d, w, m, r, Q>) -> Lived<c, w, m, r, Q>:
  match z:
    case W.Run{w2, m2, us2, b, e, ok, la, fu, q}:
      Lived{w2, m2, us2, b, e, ok, la, P.Uses{d, hd, fu}, q}

# v is the body of the def at the index i, whose place is self. us is the array of the uses, with any content
def live(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, hc: Su.Checks(c), +us: Lf.Leaf<U32>, fu: P.Uses<us>, +self: U32, +v: U32, +V: Bk.Term, +i: Nat,
  pv: St.Is(c, w, v, V), cv: Bo.True(St.Closed(V)), ps: St.Placed(St.Ctx.ds(c), self, i)
) -> Lived<c, w, m, L.Live.of(St.st(m), Ar.arr(U32, us), self, v), Bo.True(Lv.Def.is_live(St.Ctx.ds(c), i, V))>:
  match fu:
    case P.Uses{+d, +hd, fu}:
      lived(c, d, hd, w, m, L.Live.of(St.st(m), Ar.arr(U32, us), self, v), Bo.True(Lv.Def.is_live(St.Ctx.ds(c), i, V)),
        Lr.live_at(c, d, hd, i, hc, self, ps, w, m, ok, us, fu, v, V, pv, cv))
