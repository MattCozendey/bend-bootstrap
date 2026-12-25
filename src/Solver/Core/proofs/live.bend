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

# The law of the live check
# =========================

# us2: the array of the uses, which has the same size at all times
type Lived<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: L.Lived, -Q: Data> is Data:
  Lived{
    -w2: Mg.Rows, m2: St.M, us2: Ar.Tree<U32>, b: Bool, e: {r == L.Lived{St.st(m2), Ar.arr(U32, us2), b} : L.Lived}, ok: St.Ok<c, w2, m2>,
    la: St.Later<w, m, w2, m2>, fu: P.Full(U32, 18n, us2), q: St.If<b, St.May<m2, Q>>}

# v is the body of the def at the index i, whose place is self. us is the array of the uses, with any content
def live(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, hc: Su.Checks(c), +us: Ar.Tree<U32>, fu: P.Full(U32, 18n, us), +self: U32, +v: U32, +V: Bk.Term, +i: Nat,
  pv: St.Is(c, w, v, V), cv: {St.Closed(V) == True{} : Bool}, ps: {St.Placed(St.Ctx.ds(c), self, i) == True{} : Bool}
) -> Lived<c, w, m, L.Live.of(St.st(m), Ar.arr(U32, us), self, v), {Lv.Def.is_live(St.Ctx.ds(c), i, V) == True{} : Bool}>:
  {==}
