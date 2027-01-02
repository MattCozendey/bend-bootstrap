import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/subst.bend as Sb
import ../../../Theory/proofs/meta_subst.bend as MS
import ../../../Theory/proofs/free.bend as Fr
import ../../../Theory/proofs/free_typed.bend as FT
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Theory/proofs/meta_fits.bend as MF
import ./meaning.bend as Mg
import ./state.bend as St
import ./store.bend as Sl
import ./check_job.bend as J
import ../../../Theory/proofs/act.bend as Ac
import ../../../Shared/proofs/kit.bend as K
import ../../../Theory/proofs/typed_open.bend as Typ

# The rules, on claims
# ====================

# a term that needs no index is the same with any values
def at_tight(+T: Bk.Term, +xs: List<&2, Bk.Term>, h: Sl.Tight(T)) -> {T == J.At(T, xs) : Bk.Term}:
  MS.closed_any(T, xs, 0n, Ac.loose_closed(T, 0n, (%Equal.sym(Nat, Mg.Term.loose(T), 0n, h) : K.Yes(Nat.is_le(_, 0n)); {==})))

# the two sides in other words
def holds_is(-c: St.Ctx, -cs: FT.Cells(), -X: Bk.Term, -X2: Bk.Term, -Y: Bk.Term, -Y2: Bk.Term, ex: {X == X2 : Bk.Term}, ey: {Y == Y2 : Bk.Term}, p: J.Holds(c, cs, X, Y)) -> J.Holds(c, cs, X2, Y2):
  %ex : J.Holds(c, cs, _, Y2)
  %ey : J.Holds(c, cs, X, _)
  p

def body_is(+F: Bk.Term, +x: Bk.Term, +xs: List<&2, Bk.Term>) -> {J.At(F, Con{x, xs}) == Ev.Term.inst(Ev.Term.subst(F, xs, 1n), x) : Bk.Term}:
  Equal.sym(Bk.Term, Ev.Term.inst(Ev.Term.subst(F, xs, 1n), x), J.At(F, Con{x, xs}), Sb.subst_inst(F, xs, x))

def app(
  +c: St.Ctx, +cs: FT.Cells(), +q: Bk.Quan, +F: Bk.Term, +X: Bk.Term, +D: Bk.Term, +K0: Bk.Term, pf: J.Holds(c, cs, F, Bk.Term.All{q, D, K0}), px: J.Holds(c, cs, X, D)
) -> J.Holds(c, cs, Bk.Term.App{q, F, X}, Ev.Term.inst(K0, X)):
  TD.TypedD.app{q, FT.Bd(FT.Cells.len(cs), F, 0n), FT.Bd(FT.Cells.len(cs), X, 0n), FT.Bd(FT.Cells.len(cs), D, 0n), FT.Bd(FT.Cells.len(cs), K0, 1n), pf, px, {==}, MS.bound_inst(K0, X, 0n, FT.Cells.len(cs), 0n)}

def enu(-c: St.Ctx, -cs: FT.Cells(), +ks: List<&2, Mg.Name>) -> J.Holds(c, cs, Bk.Term.Enu{ks}, Th.Term.T2()):
  TD.TypedD.enu{ks, {==}, {==}}

# a type to which Y runs is as good as Y
def back(+c: St.Ctx, +so: Fr.Solid(St.Ctx.ds(c)), +cs: FT.Cells(), -X: Bk.Term, +Y: Bk.Term, +Y2: Bk.Term, r: MF.Run<St.Ctx.ds(c), Y, Y2>, p: J.Holds(c, cs, X, Y2)) -> J.Holds(c, cs, X, Y):
  FT.typed_fits(St.Ctx.ds(c), so, FT.Ctx(cs), FT.Cells.len(cs), FT.Bd(FT.Cells.len(cs), X, 0n), Y2, Y, p, TD.FitsD.conv{TD.ConvD{Y2, MF.Run.refl{{==}}, r}})

def run(+c: St.Ctx, +so: Fr.Solid(St.Ctx.ds(c)), +cs: FT.Cells(), -X: Bk.Term, +Y: Bk.Term, +Y2: Bk.Term, r: MF.Run<St.Ctx.ds(c), Y, Y2>, p: J.Holds(c, cs, X, Y)) -> J.Holds(c, cs, X, Y2):
  FT.typed_run(St.Ctx.ds(c), so, FT.Ctx(cs), FT.Cells.len(cs), FT.Bd(FT.Cells.len(cs), X, 0n), Y, Y2, p, r)

# P with its two values and those of xs
def two_is(+P: Bk.Term, +h: Bk.Term, +x: Bk.Term, +xs: List<&2, Bk.Term>) -> {J.At(P, Con{h, Con{x, xs}}) == FT.At2(Ev.Term.subst(P, xs, 2n), h, x) : Bk.Term}:
  +t1 = Ev.Term.subst(P, xs, 2n)
  %Equal.sym(Bk.Term, J.At(P, Con{h, Con{x, xs}}), Ev.Term.subst(Ev.Term.subst(P, Con{x, xs}, 1n), [h], 0n), Sb.subst_inst.at(P, Con{x, xs}, h, 0n)) : {_ == FT.At2(t1, h, x) : Bk.Term}
  %Equal.sym(Bk.Term, Ev.Term.subst(P, Con{x, xs}, 1n), Ev.Term.subst(t1, [x], 1n), Sb.subst_inst.at(P, xs, x, 1n)) : {Ev.Term.subst(_, [h], 0n) == FT.At2(t1, h, x) : Bk.Term}
  Equal.sym(Bk.Term, FT.At2(t1, h, x), Ev.Term.subst(Ev.Term.subst(t1, [x], 1n), [h], 0n), Sb.subst_inst.at(t1, [x], h, 0n))
