import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Compiler/shared/wasm/kit.bend as K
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

# The rules, on claims
# ====================

def T1() -> Bk.Term:
  Th.Term.T1()

# a term that needs no index is the same with any values
def at_tight(+T: Bk.Term, +xs: List<&2, Bk.Term>, h: Sl.Tight(T)) -> {T == J.At(T, xs) : Bk.Term}:
  MS.closed_any(T, xs, 0n, Fr.loose_closed(T, 0n, (%Equal.sym(Nat, Mg.Term.loose(T), 0n, h) : {Nat.is_le(_, 0n) == True{} : Bool}; {==})))

# the two sides in other words
def holds_is(-c: St.Ctx, -cs: FT.Cells(), -X: Bk.Term, -X2: Bk.Term, -Y: Bk.Term, -Y2: Bk.Term, ex: {X == X2 : Bk.Term}, ey: {Y == Y2 : Bk.Term}, p: J.Holds(c, cs, X, Y)) -> J.Holds(c, cs, X2, Y2):
  %ex : J.Holds(c, cs, _, Y2)
  %ey : J.Holds(c, cs, X, _)
  p

def body_is(+F: Bk.Term, +x: Bk.Term, +xs: List<&2, Bk.Term>) -> {J.At(F, Con{x, xs}) == Ev.Term.inst(Ev.Term.subst(F, xs, 1n), x) : Bk.Term}:
  Equal.sym(Bk.Term, Ev.Term.inst(Ev.Term.subst(F, xs, 1n), x), J.At(F, Con{x, xs}), Sb.subst_inst(F, xs, x))

def lam(
  +c: St.Ctx, +so: Fr.Solid(St.Ctx.ds(c)), +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +q: Bk.Quan, +p: Bk.Quan, +D: Bk.Term, +W: Bk.Term, +F: Bk.Term, +K0: Bk.Term, +Y1: Bk.Term,
  eY: {Y1 == Ev.Term.inst(K0, Fr.Term.free(FT.Cells.len(cs))) : Bk.Term}, el: {Ev.Quan.lives_as(p, q) == True{} : Bool}, r: MF.Run<St.Ctx.ds(c), D, W>,
  pd: TD.TypedD.data(St.Ctx.ds(c), FT.Ctx(cs), q, FT.Bd(FT.Cells.len(cs), W, 0n)), bF: FT.Below(FT.Cells.len(cs), Ev.Term.subst(F, xs, 1n)), bK: FT.Below(FT.Cells.len(cs), K0),
  pf: J.Holds(c, Con{FT.Cell{Fr.Term.free(FT.Cells.len(cs)), D}, cs}, J.At(F, Con{Fr.Term.free(FT.Cells.len(cs)), xs}), Y1)
) -> J.Holds(c, cs, J.At(Bk.Term.Lam{q, F}, xs), Bk.Term.All{p, D, K0}):
  FT.rule_lam(St.Ctx.ds(c), so, FT.Ctx(cs), FT.Cells.len(cs), q, p, D, W, Ev.Term.subst(F, xs, 1n), K0, el, r, pd, bF, bK,
    holds_is(c, Con{FT.Cell{Fr.Term.free(FT.Cells.len(cs)), D}, cs}, J.At(F, Con{Fr.Term.free(FT.Cells.len(cs)), xs}), Ev.Term.inst(Ev.Term.subst(F, xs, 1n), Fr.Term.free(FT.Cells.len(cs))),
      Y1, Ev.Term.inst(K0, Fr.Term.free(FT.Cells.len(cs))), body_is(F, Fr.Term.free(FT.Cells.len(cs)), xs), eY, pf))

def all(
  +c: St.Ctx, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +q: Bk.Quan, +A: Bk.Term, +D: Bk.Term, bD: FT.Below(FT.Cells.len(cs), Ev.Term.subst(D, xs, 1n)),
  pA: J.Holds(c, cs, J.At(A, xs), Th.Term.kindof(q, Th.Term.T1())), pB: J.Holds(c, Con{FT.Cell{Fr.Term.free(FT.Cells.len(cs)), J.At(A, xs)}, cs}, J.At(D, Con{Fr.Term.free(FT.Cells.len(cs)), xs}), Th.Term.T1())
) -> J.Holds(c, cs, J.At(Bk.Term.All{q, A, D}, xs), Th.Term.T1()):
  FT.rule_all(St.Ctx.ds(c), FT.Ctx(cs), FT.Cells.len(cs), q, J.At(A, xs), Ev.Term.subst(D, xs, 1n),
    (%FT.kindof_bound(q, FT.Cells.len(cs), Th.Term.T1()) : TD.TypedD<St.Ctx.ds(c), FT.Ctx(cs), FT.Bd(FT.Cells.len(cs), J.At(A, xs), 0n), _>; pA), bD,
    holds_is(c, Con{FT.Cell{Fr.Term.free(FT.Cells.len(cs)), J.At(A, xs)}, cs}, J.At(D, Con{Fr.Term.free(FT.Cells.len(cs)), xs}), Ev.Term.inst(Ev.Term.subst(D, xs, 1n), Fr.Term.free(FT.Cells.len(cs))),
      Th.Term.T1(), Th.Term.T1(), body_is(D, Fr.Term.free(FT.Cells.len(cs)), xs), {==}, pB))

def sig(
  +c: St.Ctx, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +q: Bk.Quan, +A: Bk.Term, +D: Bk.Term, +g: Bk.Term, bD: FT.Below(FT.Cells.len(cs), Ev.Term.subst(D, xs, 1n)), bg: FT.Below(FT.Cells.len(cs), g),
  pA: J.Holds(c, cs, J.At(A, xs), Th.Term.kindof(q, Bk.Term.Typ{g})), pB: J.Holds(c, Con{FT.Cell{Fr.Term.free(FT.Cells.len(cs)), J.At(A, xs)}, cs}, J.At(D, Con{Fr.Term.free(FT.Cells.len(cs)), xs}), Bk.Term.Typ{g})
) -> J.Holds(c, cs, J.At(Bk.Term.Sig{q, A, D}, xs), Bk.Term.Typ{g}):
  FT.rule_sig(St.Ctx.ds(c), FT.Ctx(cs), FT.Cells.len(cs), q, J.At(A, xs), Ev.Term.subst(D, xs, 1n), g, pA, bD, bg,
    holds_is(c, Con{FT.Cell{Fr.Term.free(FT.Cells.len(cs)), J.At(A, xs)}, cs}, J.At(D, Con{Fr.Term.free(FT.Cells.len(cs)), xs}), Ev.Term.inst(Ev.Term.subst(D, xs, 1n), Fr.Term.free(FT.Cells.len(cs))),
      Bk.Term.Typ{g}, Bk.Term.Typ{g}, body_is(D, Fr.Term.free(FT.Cells.len(cs)), xs), {==}, pB))

# the value V goes in place of the variable
def let(
  +c: St.Ctx, +so: Fr.Solid(St.Ctx.ds(c)), +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +q: Bk.Quan, +V: Bk.Term, +D: Bk.Term, +W: Bk.Term, +F: Bk.Term, +Y: Bk.Term,
  +pv: J.Holds(c, cs, J.At(V, xs), D), r: MF.Run<St.Ctx.ds(c), D, W>, pd: TD.TypedD.data(St.Ctx.ds(c), FT.Ctx(cs), q, FT.Bd(FT.Cells.len(cs), W, 0n)),
  bV: FT.Below(FT.Cells.len(cs), J.At(V, xs)), bF: FT.Below(FT.Cells.len(cs), Ev.Term.subst(F, xs, 1n)), bY: FT.Below(FT.Cells.len(cs), Y),
  pf: J.Holds(c, Con{FT.Cell{J.At(V, xs), D}, cs}, J.At(F, Con{J.At(V, xs), xs}), Y)
) -> J.Holds(c, cs, J.At(Bk.Term.Let{q, V, F}, xs), Y):
  FT.rule_let(St.Ctx.ds(c), so, FT.Ctx(cs), FT.Cells.len(cs), q, J.At(V, xs), D, W, Ev.Term.subst(F, xs, 1n), Y, pv, r, pd, bV, bF, bY,
    holds_is(c, Con{FT.Cell{J.At(V, xs), D}, cs}, J.At(F, Con{J.At(V, xs), xs}), Ev.Term.inst(Ev.Term.subst(F, xs, 1n), J.At(V, xs)), Y, Y, body_is(F, J.At(V, xs), xs), {==}, pf))

def app(
  +c: St.Ctx, +cs: FT.Cells(), +q: Bk.Quan, +F: Bk.Term, +X: Bk.Term, +D: Bk.Term, +K0: Bk.Term, pf: J.Holds(c, cs, F, Bk.Term.All{q, D, K0}), px: J.Holds(c, cs, X, D)
) -> J.Holds(c, cs, Bk.Term.App{q, F, X}, Ev.Term.inst(K0, X)):
  FT.rule_app(St.Ctx.ds(c), FT.Ctx(cs), FT.Cells.len(cs), q, F, X, D, K0, pf, px)

def tup(
  +c: St.Ctx, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +q: Bk.Quan, +X: Bk.Term, +Z: Bk.Term, +D: Bk.Term, +K0: Bk.Term, px: J.Holds(c, cs, J.At(X, xs), D), pz: J.Holds(c, cs, J.At(Z, xs), Ev.Term.inst(K0, J.At(X, xs)))
) -> J.Holds(c, cs, J.At(Bk.Term.Tup{q, X, Z}, xs), Bk.Term.Sig{q, D, K0}):
  FT.rule_tup(St.Ctx.ds(c), FT.Ctx(cs), FT.Cells.len(cs), q, J.At(X, xs), J.At(Z, xs), D, K0, px, pz)

def ann(
  +c: St.Ctx, +cs: FT.Cells(), +X: Bk.Term, +D: Bk.Term, pD: J.Holds(c, cs, D, Th.Term.T1()), px: J.Holds(c, cs, X, D)
) -> J.Holds(c, cs, Bk.Term.Ann{X, D}, D):
  TD.TypedD.ann{FT.Bd(FT.Cells.len(cs), X, 0n), pD, px, {==}}

def typ(+c: St.Ctx, +cs: FT.Cells(), +q: Bk.Term, p: J.Holds(c, cs, q, Bk.Term.Enu{Th.Names.quans()})) -> J.Holds(c, cs, Bk.Term.Typ{q}, Th.Term.T1()):
  TD.TypedD.typ{FT.Bd(FT.Cells.len(cs), q, 0n), p, {==}, {==}}

def min(+c: St.Ctx, +cs: FT.Cells(), +a: Bk.Term, +b: Bk.Term, p: J.Holds(c, cs, a, Bk.Term.Enu{Th.Names.quans()}), r: J.Holds(c, cs, b, Bk.Term.Enu{Th.Names.quans()})) -> J.Holds(c, cs, Bk.Term.Min{a, b}, Bk.Term.Enu{Th.Names.quans()}):
  TD.TypedD.min{FT.Bd(FT.Cells.len(cs), a, 0n), FT.Bd(FT.Cells.len(cs), b, 0n), p, r, {==}, {==}}

def enu(-c: St.Ctx, -cs: FT.Cells(), +ks: List<&2, Mg.Name>) -> J.Holds(c, cs, Bk.Term.Enu{ks}, Th.Term.T2()):
  TD.TypedD.enu{ks, {==}, {==}}

def lab(-c: St.Ctx, -cs: FT.Cells(), +k: Mg.Name, +ks: List<&2, Mg.Name>, h: {Th.Names.has(ks, k) == True{} : Bool}) -> J.Holds(c, cs, Bk.Term.Lab{k}, Bk.Term.Enu{ks}):
  TD.TypedD.lab{k, ks, h, {==}, {==}}

def eql(
  +c: St.Ctx, +cs: FT.Cells(), +a: Bk.Term, +b: Bk.Term, +D: Bk.Term, pD: J.Holds(c, cs, D, Th.Term.T1()), pa: J.Holds(c, cs, a, D), pb: J.Holds(c, cs, b, D)
) -> J.Holds(c, cs, Bk.Term.Eql{a, b, D}, Th.Term.T2()):
  TD.TypedD.eql{FT.Bd(FT.Cells.len(cs), a, 0n), FT.Bd(FT.Cells.len(cs), b, 0n), FT.Bd(FT.Cells.len(cs), D, 0n), pD, pa, pb, {==}, {==}}

def rfl(
  +c: St.Ctx, +so: Fr.Solid(St.Ctx.ds(c)), +cs: FT.Cells(), +a: Bk.Term, +b: Bk.Term, +D: Bk.Term, e: TD.ConvD<St.Ctx.ds(c), a, b>
) -> J.Holds(c, cs, Bk.Term.Rfl{}, Bk.Term.Eql{a, b, D}):
  TD.TypedD.rfl{FT.Bd(FT.Cells.len(cs), a, 0n), FT.Bd(FT.Cells.len(cs), b, 0n), FT.Bd(FT.Cells.len(cs), D, 0n), Fr.conv_bound(St.Ctx.ds(c), a, b, e, so, 0n, FT.Cells.len(cs), 0n), {==}, {==}}

# a type to which Y runs is as good as Y
def back(+c: St.Ctx, +so: Fr.Solid(St.Ctx.ds(c)), +cs: FT.Cells(), -X: Bk.Term, +Y: Bk.Term, +Y2: Bk.Term, r: MF.Run<St.Ctx.ds(c), Y, Y2>, p: J.Holds(c, cs, X, Y2)) -> J.Holds(c, cs, X, Y):
  FT.typed_back(St.Ctx.ds(c), so, FT.Ctx(cs), FT.Cells.len(cs), FT.Bd(FT.Cells.len(cs), X, 0n), Y, Y2, p, r)

def run(+c: St.Ctx, +so: Fr.Solid(St.Ctx.ds(c)), +cs: FT.Cells(), -X: Bk.Term, +Y: Bk.Term, +Y2: Bk.Term, r: MF.Run<St.Ctx.ds(c), Y, Y2>, p: J.Holds(c, cs, X, Y)) -> J.Holds(c, cs, X, Y2):
  FT.typed_run(St.Ctx.ds(c), so, FT.Ctx(cs), FT.Cells.len(cs), FT.Bd(FT.Cells.len(cs), X, 0n), Y, Y2, p, r)

def fits(+c: St.Ctx, +so: Fr.Solid(St.Ctx.ds(c)), +cs: FT.Cells(), -X: Bk.Term, +Y: Bk.Term, +Y2: Bk.Term, r: TD.FitsD<St.Ctx.ds(c), Y, Y2>, p: J.Holds(c, cs, X, Y)) -> J.Holds(c, cs, X, Y2):
  FT.typed_fits(St.Ctx.ds(c), so, FT.Ctx(cs), FT.Cells.len(cs), FT.Bd(FT.Cells.len(cs), X, 0n), Y, Y2, p, r)

def prj(
  +c: St.Ctx, +so: Fr.Solid(St.Ctx.ds(c)), +cs: FT.Cells(), +q: Bk.Quan, +r: Bk.Quan, +H: Bk.Term, +D: Bk.Term, +A: Bk.Term, +G: Bk.Term, +P: Bk.Term, el: {Ev.Quan.live(q) == True{} : Bool},
  rd: MF.Run<St.Ctx.ds(c), D, Bk.Term.Sig{r, A, G}>, ph: J.Holds(c, cs, H, Bk.Term.All{Ev.Quan.fld(r, q), A, Bk.Term.All{q, G, Th.Term.at_pair(r, P)}})
) -> J.Holds(c, cs, Bk.Term.Prj{H}, Bk.Term.All{q, D, P}):
  FT.rule_prj(St.Ctx.ds(c), so, FT.Ctx(cs), FT.Cells.len(cs), q, r, H, D, A, G, P, el, rd, ph)

def mat(
  +c: St.Ctx, +so: Fr.Solid(St.Ctx.ds(c)), +cs: FT.Cells(), +q: Bk.Quan, +k: Mg.Name, +ks: List<&2, Mg.Name>, +H: Bk.Term, +M: Bk.Term, +D: Bk.Term, +P: Bk.Term, el: {Ev.Quan.live(q) == True{} : Bool},
  ek: {Th.Names.has(ks, k) == True{} : Bool}, rd: MF.Run<St.Ctx.ds(c), D, Bk.Term.Enu{ks}>, ph: J.Holds(c, cs, H, Ev.Term.inst(P, Bk.Term.Lab{k})),
  pm: J.Holds(c, cs, M, Bk.Term.All{q, Bk.Term.Enu{Th.Names.erase(ks, k)}, P})
) -> J.Holds(c, cs, Bk.Term.Mat{k, H, M}, Bk.Term.All{q, D, P}):
  FT.rule_mat(St.Ctx.ds(c), so, FT.Ctx(cs), FT.Cells.len(cs), q, k, ks, H, M, D, P, el, ek, rd, ph, pm)

def efq(
  +c: St.Ctx, +so: Fr.Solid(St.Ctx.ds(c)), +cs: FT.Cells(), +q: Bk.Quan, +D: Bk.Term, +P: Bk.Term, el: {Ev.Quan.live(q) == True{} : Bool}, rd: MF.Run<St.Ctx.ds(c), D, Bk.Term.Enu{Nil{}}>
) -> J.Holds(c, cs, Bk.Term.Efq{}, Bk.Term.All{q, D, P}):
  FT.rule_efq(St.Ctx.ds(c), so, FT.Ctx(cs), FT.Cells.len(cs), q, D, P, el, rd)

# P with its two values and those of xs
def two_is(+P: Bk.Term, +h: Bk.Term, +x: Bk.Term, +xs: List<&2, Bk.Term>) -> {J.At(P, Con{h, Con{x, xs}}) == FT.At2(Ev.Term.subst(P, xs, 2n), h, x) : Bk.Term}:
  %Equal.sym(Bk.Term, J.At(P, Con{h, Con{x, xs}}), Ev.Term.subst(Ev.Term.subst(P, Con{x, xs}, 1n), [h], 0n), Sb.subst_inst.at(P, Con{x, xs}, h, 0n)) : {_ == FT.At2(Ev.Term.subst(P, xs, 2n), h, x) : Bk.Term}
  %Equal.sym(Bk.Term, Ev.Term.subst(P, Con{x, xs}, 1n), Ev.Term.subst(Ev.Term.subst(P, xs, 2n), [x], 1n), Sb.subst_inst.at(P, xs, x, 1n)) : {Ev.Term.subst(_, [h], 0n) == FT.At2(Ev.Term.subst(P, xs, 2n), h, x) : Bk.Term}
  Equal.sym(Bk.Term, FT.At2(Ev.Term.subst(P, xs, 2n), h, x), Ev.Term.subst(Ev.Term.subst(Ev.Term.subst(P, xs, 2n), [x], 1n), [h], 0n), Sb.subst_inst.at(Ev.Term.subst(P, xs, 2n), [x], h, 0n))

def rwt(
  +c: St.Ctx, +so: Fr.Solid(St.Ctx.ds(c)), +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +R: Bk.Term, +P: Bk.Term, +F: Bk.Term, +a: Bk.Term, +b: Bk.Term, +D: Bk.Term, +Y: Bk.Term,
  pe: J.Holds(c, cs, J.At(R, xs), Bk.Term.Eql{a, b, D}), ba: FT.Below(FT.Cells.len(cs), a), bD: FT.Below(FT.Cells.len(cs), D), bP: FT.Below(FT.Cells.len(cs), Ev.Term.subst(P, xs, 2n)),
  pP: J.Holds(c, Con{FT.Cell{Fr.Term.free(1n+FT.Cells.len(cs)), Bk.Term.Eql{a, Fr.Term.free(FT.Cells.len(cs)), D}}, Con{FT.Cell{Fr.Term.free(FT.Cells.len(cs)), D}, cs}},
    J.At(P, Con{Fr.Term.free(1n+FT.Cells.len(cs)), Con{Fr.Term.free(FT.Cells.len(cs)), xs}}), Th.Term.T1()),
  pt: TD.FitsD<St.Ctx.ds(c), J.At(P, Con{J.At(R, xs), Con{b, xs}}), Y>, pf: J.Holds(c, cs, J.At(F, xs), J.At(P, Con{Bk.Term.Rfl{}, Con{a, xs}}))
) -> J.Holds(c, cs, J.At(Bk.Term.Rwt{R, P, F}, xs), Y):
  FT.rule_rwt(St.Ctx.ds(c), so, FT.Ctx(cs), FT.Cells.len(cs), J.At(R, xs), Ev.Term.subst(P, xs, 2n), J.At(F, xs), a, b, D, Y, pe, ba, bD, bP,
    holds_is(c, Con{FT.Cell{Fr.Term.free(1n+FT.Cells.len(cs)), Bk.Term.Eql{a, Fr.Term.free(FT.Cells.len(cs)), D}}, Con{FT.Cell{Fr.Term.free(FT.Cells.len(cs)), D}, cs}},
      J.At(P, Con{Fr.Term.free(1n+FT.Cells.len(cs)), Con{Fr.Term.free(FT.Cells.len(cs)), xs}}), FT.At2(Ev.Term.subst(P, xs, 2n), Fr.Term.free(1n+FT.Cells.len(cs)), Fr.Term.free(FT.Cells.len(cs))),
      Th.Term.T1(), Th.Term.T1(), two_is(P, Fr.Term.free(1n+FT.Cells.len(cs)), Fr.Term.free(FT.Cells.len(cs)), xs), {==}, pP),
    (%two_is(P, J.At(R, xs), b, xs) : TD.FitsD<St.Ctx.ds(c), _, Y>; pt),
    holds_is(c, cs, J.At(F, xs), J.At(F, xs), J.At(P, Con{Bk.Term.Rfl{}, Con{a, xs}}), FT.At2(Ev.Term.subst(P, xs, 2n), Bk.Term.Rfl{}, a), {==}, two_is(P, Bk.Term.Rfl{}, a, xs), pf))
