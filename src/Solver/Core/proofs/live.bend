import Base
import ../../../Book/impl.bend as Bk
import ../../../Theory/live.bend as Lv
import ../store.bend as S
import ../live.bend as L
import ./meaning.bend as Mg
import ./array.bend as Ar
import ./places.bend as P
import ./state.bend as St
import ./subst.bend as Su
import ./live_walk.bend as W
import ./live_run.bend as Lr
import ./live_ref.bend as Liv
import ../../../Shared/proofs/kit.bend as Kit
import ./live_theory.bend as Liv2
import ./store_keep.bend as Sto
import ../../../Shared/proofs/double.bend as Dou

# The law of the live check
# =========================

# us2: the array of the uses
type Lived<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: L.Lived, -Q: Data> is Data:
  Lived{
    -w2: Mg.Rows, m2: St.M, us2: Ar.Tree<U32>, b: Bool, e: {r == L.Lived{St.st(m2), Ar.arr(U32, us2), b} : L.Lived}, ok: St.Ok<c, w2, m2>,
    la: St.Later<w, m, w2, m2>, fu: P.Uses<us2>, q: St.If<b, St.May<m2, Q>>}

# v is the body of the def at the index i, whose place is self. us is the array of the uses, with any content
def live(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, hc: Su.Checks(c), +us: Ar.Tree<U32>, fu: P.Uses<us>, +self: U32, +v: U32, +V: Bk.Term, +i: Nat,
  pv: St.Is(c, w, v, V), cv: {St.Closed(V) == True{} : Bool}, ps: St.Placed(St.Ctx.ds(c), self, i)
) -> Lived<c, w, m, L.Live.of(St.st(m), Ar.arr(U32, us), self, v), {Lv.Def.is_live(St.Ctx.ds(c), i, V) == True{} : Bool}>:
  match fu:
    case P.Uses{+d, +hd, fu}:
      {\{W.Run: w2 => m2 => us2 => b => e => ok2 => la => fu2 => q => Lived{w2, m2, us2, b, e, ok2, la, P.Uses{d, hd, fu2}, q}; \{}} : @z2: W.Run<c, d, w, m, L.Live.of(St.st(m), Ar.arr(U32, us), self, v), {Lv.Def.is_live(St.Ctx.ds(c), i, V) == True{} : Bool}> -> Lived<c, w, m, L.Live.of(St.st(m), Ar.arr(U32, us), self, v), {Lv.Def.is_live(St.Ctx.ds(c), i, V) == True{} : Bool}>}(Lr.live_at(c, d, hd, i, hc, self, ps, w, m, ok, us, fu, v, V, pv, cv))
