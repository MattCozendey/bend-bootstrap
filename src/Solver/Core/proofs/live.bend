import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/live.bend as Lv
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Theory/proofs/meta_fits.bend as MF
import ../store.bend as S
import ../eval.bend as E
import ../conv.bend as Cv
import ../check.bend as Ch
import ../live.bend as L
import ./meaning.bend as Mg
import ./known_terms.bend as K
import ./array.bend as Ar
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./eval.bend as El

# The law of the live check
# =========================

type Lived<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: L.Lived, -Q: Data> is Type:
  Lived{
    w2: Mg.Rows, m2: St.M, uses: Array<U32>, b: Bool, e: {r == L.Lived{St.st(m2), uses, b} : L.Lived}, ok: St.Ok<c, w2, m2>,
    la: St.Later<w, m, w2, m2>, q: St.If<b, St.May<m2, Q>>}

# v is the body of the def at the index i, whose place is self
def live(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, hc: Su.Checks(c), ba: Sl.Base<c>, uses: Array<U32>, +self: U32, +v: U32, +V: Bk.Term, +i: Nat,
  pv: St.Is(c, w, v, V), cv: {St.Closed(V) == True{} : Bool}, ps: {St.Placed(St.Ctx.ds(c), self, i) == True{} : Bool},
  hi: {Nat.is_lt(i, List.length(&2, Bk.Def, St.Ctx.ds(c))) == True{} : Bool}
) -> Lived<c, w, m, L.Live.of(St.st(m), uses, self, v), {Lv.Def.is_live(St.Ctx.ds(c), i, V) == True{} : Bool}>:
  {==}
