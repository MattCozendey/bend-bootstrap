import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Solver/spec.bend as D
import ../../Solver/Core/solver_laws.bend as Sl
import ../../Compiler/shared/wasm/kit.bend as K
import ../impl.bend as Th
import ../../Shared/shared.bend as Sd
import ./meta_par.bend as MP
import ./part_book.bend as Pb
import ./weak_rel.bend as W
import ./weak_hide.bend as Hi
import ./weak_view.bend as V
import ./weak_ops.bend as O
import ./weak_fits.bend as F

# From a closed part to the book
# ==============================
#
# What is typed in a closed part of a book is typed in the book, for Th.Typed: `typed` for the terms with
# the inert names, and def_typed for a def that names only defs of the part. For the first-order
# derivations, ./part_typed.bend has it without the terms being closed under ks. The cases are made by a
# script from the rules of ../impl.bend.

def E(t: Bk.Term, ks: W.Names()) -> Bk.Term:
  Hi.E(t, ks)

def Es(G: List<&2, Bk.Term>, ks: W.Names()) -> List<&2, Bk.Term>:
  O.Es(G, ks)

def Em(m: Maybe<Bk.Term>, ks: W.Names()) -> Maybe<Bk.Term>:
  match m:
    case None{}:
      None{}
    case Some{t}:
      Some{E(t, ks)}

def ctx(G: List<&2, Bk.Term>, +ks: W.Names(), i: Nat) -> {Em(Th.Ctx.get(G, i), ks) == Th.Ctx.get(Es(G, ks), i) : Maybe<Bk.Term>}:
  match G i:
    case Nil{} _:
      {==}
    case Con{_, _} 0n:
      {==}
    case Con{_, rest} 1n+j:
      ctx(rest, ks, j)

def ctx_of(-G: List<&2, Bk.Term>, +ks: W.Names(), +i: Nat, +H0: List<&2, Bk.Term>, eH: {H0 == G : List<&2, Bk.Term>}) -> {Em(Th.Ctx.get(G, i), ks) == Th.Ctx.get(Es(G, ks), i) : Maybe<Bk.Term>}:
  %eH : {Em(Th.Ctx.get(_, i), ks) == Th.Ctx.get(Es(_, ks), i) : Maybe<Bk.Term>}
  ctx(H0, ks, i)

def kinds(q0: Bk.Quan, -K0: Bk.Term, -ks: W.Names()) -> {E(Th.Term.kindof(q0, K0), ks) == Th.Term.kindof(q0, E(K0, ks)) : Bk.Term}:
  match q0:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

# the type of the reference, under a substitution
def ref_type(+ds: W.Defs(), +ks: W.Names(), +hw: {Sl.Defs.within(D.Defs.keep(ds, ks), ks) == True{} : Bool}, +k: W.Name(), +nm: W.Name(), +J: Bk.Term, +v: Bk.Term, +o: Bool, +e: List<&2, Bk.Term>, +eg: {Ev.Book.get(D.Defs.keep(ds, ks), k) == Some{Bk.Def{nm, J, v, o}} : Maybe<Bk.Def>}) -> {E(Ev.Term.subst(J, e, 0n), ks) == Ev.Term.subst(J, Es(e, ks), 0n) : Bk.Term}:
  %Hi.E.same(J, ks, K.and.l(Sl.Term.within(J, ks), Sl.Term.within(v, ks), V.in_def(ds, ks, k, nm, J, v, o, hw, eg))) : {E(Ev.Term.subst(J, e, 0n), ks) == Ev.Term.subst(_, Es(e, ks), 0n) : Bk.Term}
  O.substs(J, e, ks, 0n)

def ref_name(+ds: W.Defs(), +ks: W.Names(), +k: W.Name(), -d: Bk.Def, eg: {Ev.Book.get(D.Defs.keep(ds, ks), k) == Some{d} : Maybe<Bk.Def>}) -> {E(Bk.Term.Ref{k}, ks) == Bk.Term.Ref{k} : Bk.Term}:
  %Equal.sym(Bool, Th.Names.has(ks, k), True{}, Pb.get_has(ds, ks, k, d, eg)) : {Hi.E.ref(_, k) == Bk.Term.Ref{k} : Bk.Term}
  {==}

# the type that J has, with P under two terms
def twice(+G0: Bk.Term, +x: Bk.Term, +y: Bk.Term, +ks: W.Names()) -> {E(Ev.Term.inst(Ev.Term.inst(G0, x), y), ks) == Ev.Term.inst(Ev.Term.inst(E(G0, ks), E(x, ks)), E(y, ks)) : Bk.Term}:
  %O.insts(G0, x, ks) : {E(Ev.Term.inst(Ev.Term.inst(G0, x), y), ks) == Ev.Term.inst(_, E(y, ks)) : Bk.Term}
  O.insts(Ev.Term.inst(G0, x), y, ks)

def typed(+ds: W.Defs(), +ks: W.Names(), +hw: {Sl.Defs.within(D.Defs.keep(ds, ks), ks) == True{} : Bool}, -G: List<&2, Bk.Term>, -t: Bk.Term, -T0: Bk.Term, p0: Th.Typed<D.Defs.keep(ds, ks), G, t, T0>, +H0: List<&2, Bk.Term>, +eH: {H0 == G : List<&2, Bk.Term>}) -> Th.Typed<ds, Es(G, ks), E(t, ks), E(T0, ks)>:
  match p0:
    case Th.Typed.var{+i, +A, +eg, +et, +eT}:
      Th.Typed.var{i, E(A, ks), (%ctx_of(G, ks, i, H0, eH) : {_ == Some{E(A, ks)} : Maybe<Bk.Term>}; Equal.cong(Maybe<Bk.Term>, Maybe<Bk.Term>, m => Em(m, ks), Th.Ctx.get(G, i), Some{A}, eg)), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), t, Bk.Term.Var{i}, et),
        Equal.trans(Bk.Term, E(T0, ks), E(Ev.Term.shift(A, 1n+i, 0n), ks), Ev.Term.shift(E(A, ks), 1n+i, 0n), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), T0, Ev.Term.shift(A, 1n+i, 0n), eT), O.shifts(A, ks, 1n+i, 0n))}
    case Th.Typed.ref{+k, +nm, +J, +v, +o, +e, +eg, +et, +eT}:
      Th.Typed.ref{k, nm, J, v, o, Es(e, ks), Pb.get_part(ds, ks, k, Bk.Def{nm, J, v, o}, eg), Equal.trans(Bk.Term, E(t, ks), E(Bk.Term.Ref{k}, ks), Bk.Term.Ref{k}, Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), t, Bk.Term.Ref{k}, et), ref_name(ds, ks, k, Bk.Def{nm, J, v, o}, eg)),
        Equal.trans(Bk.Term, E(T0, ks), E(Ev.Term.subst(J, e, 0n), ks), Ev.Term.subst(J, Es(e, ks), 0n), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), T0, Ev.Term.subst(J, e, 0n), eT), ref_type(ds, ks, hw, k, nm, J, v, o, e, eg))}
    case Th.Typed.ann{+x, pT, px, +et}:
      Th.Typed.ann{E(x, ks), typed(ds, ks, hw, G, T0, Th.Term.T1(), pT, H0, eH), typed(ds, ks, hw, G, x, T0, px, H0, eH), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), t, Bk.Term.Ann{x, T0}, et)}
    case Th.Typed.lett{Bk.Quan.Q0{}, +v, +V0, +f, pv, pd, pf, +et}:
      Th.Typed.lett{Bk.Quan.Q0{}, E(v, ks), E(V0, ks), E(f, ks), typed(ds, ks, hw, G, v, V0, pv, H0, eH), Unit{}, (%O.insts(f, v, ks) : Th.Typed<ds, Es(G, ks), _, E(T0, ks)>; typed(ds, ks, hw, G, Ev.Term.inst(f, v), T0, pf, H0, eH)), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), t, Bk.Term.Let{Bk.Quan.Q0{}, v, f}, et)}
    case Th.Typed.lett{Bk.Quan.Q1{}, +v, +V0, +f, pv, pd, pf, +et}:
      Th.Typed.lett{Bk.Quan.Q1{}, E(v, ks), E(V0, ks), E(f, ks), typed(ds, ks, hw, G, v, V0, pv, H0, eH), Unit{}, (%O.insts(f, v, ks) : Th.Typed<ds, Es(G, ks), _, E(T0, ks)>; typed(ds, ks, hw, G, Ev.Term.inst(f, v), T0, pf, H0, eH)), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), t, Bk.Term.Let{Bk.Quan.Q1{}, v, f}, et)}
    case Th.Typed.lett{Bk.Quan.Q2{}, +v, +V0, +f, pv, pd, pf, +et}:
      Th.Typed.lett{Bk.Quan.Q2{}, E(v, ks), E(V0, ks), E(f, ks), typed(ds, ks, hw, G, v, V0, pv, H0, eH), typed(ds, ks, hw, G, V0, Th.Term.T2(), pd, H0, eH), (%O.insts(f, v, ks) : Th.Typed<ds, Es(G, ks), _, E(T0, ks)>; typed(ds, ks, hw, G, Ev.Term.inst(f, v), T0, pf, H0, eH)), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), t, Bk.Term.Let{Bk.Quan.Q2{}, v, f}, et)}
    case Th.Typed.typ{+g, pq, +et, +eT}:
      Th.Typed.typ{E(g, ks), typed(ds, ks, hw, G, g, Bk.Term.Enu{Th.Names.quans()}, pq, H0, eH), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), t, Bk.Term.Typ{g}, et), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), T0, Th.Term.T1(), eT)}
    case Th.Typed.min{+a, +b, pa, pb, +et, +eT}:
      Th.Typed.min{E(a, ks), E(b, ks), typed(ds, ks, hw, G, a, Bk.Term.Enu{Th.Names.quans()}, pa, H0, eH), typed(ds, ks, hw, G, b, Bk.Term.Enu{Th.Names.quans()}, pb, H0, eH), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), t, Bk.Term.Min{a, b}, et), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), T0, Bk.Term.Enu{Th.Names.quans()}, eT)}
    case Th.Typed.all{+q0, +A, +B, pA, pB, +et, +eT}:
      Th.Typed.all{q0, E(A, ks), E(B, ks), (%kinds(q0, Th.Term.T1(), ks) : Th.Typed<ds, Es(G, ks), E(A, ks), _>; typed(ds, ks, hw, G, A, Th.Term.kindof(q0, Th.Term.T1()), pA, H0, eH)), typed(ds, ks, hw, Con{A, G}, B, Th.Term.T1(), pB, Con{A, H0}, Equal.cong(List<&2, Bk.Term>, List<&2, Bk.Term>, g => Con{A, g}, H0, G, eH)), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), t, Bk.Term.All{q0, A, B}, et), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), T0, Th.Term.T1(), eT)}
    case Th.Typed.lam{Bk.Quan.Q0{}, +p, +A, +B, +f, el, pd, pf, +et, +eT}:
      Th.Typed.lam{Bk.Quan.Q0{}, p, E(A, ks), E(B, ks), E(f, ks), el, Unit{}, typed(ds, ks, hw, Con{A, G}, f, B, pf, Con{A, H0}, Equal.cong(List<&2, Bk.Term>, List<&2, Bk.Term>, g => Con{A, g}, H0, G, eH)), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), t, Bk.Term.Lam{Bk.Quan.Q0{}, f}, et), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), T0, Bk.Term.All{p, A, B}, eT)}
    case Th.Typed.lam{Bk.Quan.Q1{}, +p, +A, +B, +f, el, pd, pf, +et, +eT}:
      Th.Typed.lam{Bk.Quan.Q1{}, p, E(A, ks), E(B, ks), E(f, ks), el, Unit{}, typed(ds, ks, hw, Con{A, G}, f, B, pf, Con{A, H0}, Equal.cong(List<&2, Bk.Term>, List<&2, Bk.Term>, g => Con{A, g}, H0, G, eH)), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), t, Bk.Term.Lam{Bk.Quan.Q1{}, f}, et), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), T0, Bk.Term.All{p, A, B}, eT)}
    case Th.Typed.lam{Bk.Quan.Q2{}, +p, +A, +B, +f, el, pd, pf, +et, +eT}:
      Th.Typed.lam{Bk.Quan.Q2{}, p, E(A, ks), E(B, ks), E(f, ks), el, typed(ds, ks, hw, G, A, Th.Term.T2(), pd, H0, eH), typed(ds, ks, hw, Con{A, G}, f, B, pf, Con{A, H0}, Equal.cong(List<&2, Bk.Term>, List<&2, Bk.Term>, g => Con{A, g}, H0, G, eH)), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), t, Bk.Term.Lam{Bk.Quan.Q2{}, f}, et), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), T0, Bk.Term.All{p, A, B}, eT)}
    case Th.Typed.app{+q0, +f, +x, +A, +B, pf, px, +et, +eT}:
      Th.Typed.app{q0, E(f, ks), E(x, ks), E(A, ks), E(B, ks), typed(ds, ks, hw, G, f, Bk.Term.All{q0, A, B}, pf, H0, eH), typed(ds, ks, hw, G, x, A, px, H0, eH), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), t, Bk.Term.App{q0, f, x}, et), Equal.trans(Bk.Term, E(T0, ks), E(Ev.Term.inst(B, x), ks), Ev.Term.inst(E(B, ks), E(x, ks)), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), T0, Ev.Term.inst(B, x), eT), O.insts(B, x, ks))}
    case Th.Typed.sig{+q0, +A, +B, +g, pA, pB, +et, +eT}:
      Th.Typed.sig{q0, E(A, ks), E(B, ks), E(g, ks), (%kinds(q0, Bk.Term.Typ{g}, ks) : Th.Typed<ds, Es(G, ks), E(A, ks), _>; typed(ds, ks, hw, G, A, Th.Term.kindof(q0, Bk.Term.Typ{g}), pA, H0, eH)), (%O.ups(g, ks) : Th.Typed<ds, Con{E(A, ks), Es(G, ks)}, E(B, ks), Bk.Term.Typ{_}>; typed(ds, ks, hw, Con{A, G}, B, Bk.Term.Typ{Th.Term.up(g)}, pB, Con{A, H0}, Equal.cong(List<&2, Bk.Term>, List<&2, Bk.Term>, g => Con{A, g}, H0, G, eH))), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), t, Bk.Term.Sig{q0, A, B}, et), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), T0, Bk.Term.Typ{g}, eT)}
    case Th.Typed.tup{+q0, +a, +b, +A, +B, pa, pb, +et, +eT}:
      Th.Typed.tup{q0, E(a, ks), E(b, ks), E(A, ks), E(B, ks), typed(ds, ks, hw, G, a, A, pa, H0, eH), (%O.insts(B, a, ks) : Th.Typed<ds, Es(G, ks), E(b, ks), _>; typed(ds, ks, hw, G, b, Ev.Term.inst(B, a), pb, H0, eH)), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), t, Bk.Term.Tup{q0, a, b}, et), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), T0, Bk.Term.Sig{q0, A, B}, eT)}
    case Th.Typed.prj{+q0, +r, +h, +A, +B, +P0, el, ph, +et, +eT}:
      Th.Typed.prj{q0, r, E(h, ks), E(A, ks), E(B, ks), E(P0, ks), el, (%O.pairs(r, P0, ks) : Th.Typed<ds, Es(G, ks), E(h, ks), Bk.Term.All{Ev.Quan.fld(r, q0), E(A, ks), Bk.Term.All{q0, E(B, ks), _}}>; typed(ds, ks, hw, G, h, Bk.Term.All{Ev.Quan.fld(r, q0), A, Bk.Term.All{q0, B, Th.Term.at_pair(r, P0)}}, ph, H0, eH)), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), t, Bk.Term.Prj{h}, et), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), T0, Bk.Term.All{q0, Bk.Term.Sig{r, A, B}, P0}, eT)}
    case Th.Typed.enu{+ns, +et, +eT}:
      Th.Typed.enu{ns, Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), t, Bk.Term.Enu{ns}, et), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), T0, Th.Term.T2(), eT)}
    case Th.Typed.lab{+k, +ns, ek, +et, +eT}:
      Th.Typed.lab{k, ns, ek, Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), t, Bk.Term.Lab{k}, et), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), T0, Bk.Term.Enu{ns}, eT)}
    case Th.Typed.mat{+q0, +k, +ns, +h, +m, +P0, el, ek, ph, pm, +et, +eT}:
      Th.Typed.mat{q0, k, ns, E(h, ks), E(m, ks), E(P0, ks), el, ek, (%O.insts(P0, Bk.Term.Lab{k}, ks) : Th.Typed<ds, Es(G, ks), E(h, ks), _>; typed(ds, ks, hw, G, h, Ev.Term.inst(P0, Bk.Term.Lab{k}), ph, H0, eH)), typed(ds, ks, hw, G, m, Bk.Term.All{q0, Bk.Term.Enu{Th.Names.erase(ns, k)}, P0}, pm, H0, eH), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), t, Bk.Term.Mat{k, h, m}, et), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), T0, Bk.Term.All{q0, Bk.Term.Enu{ns}, P0}, eT)}
    case Th.Typed.efq{+q0, +P0, el, +et, +eT}:
      Th.Typed.efq{q0, E(P0, ks), el, Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), t, Bk.Term.Efq{}, et), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), T0, Bk.Term.All{q0, Bk.Term.Enu{Nil{}}, P0}, eT)}
    case Th.Typed.eql{+a, +b, +A, pA, pa, pb, +et, +eT}:
      Th.Typed.eql{E(a, ks), E(b, ks), E(A, ks), typed(ds, ks, hw, G, A, Th.Term.T1(), pA, H0, eH), typed(ds, ks, hw, G, a, A, pa, H0, eH), typed(ds, ks, hw, G, b, A, pb, H0, eH), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), t, Bk.Term.Eql{a, b, A}, et), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), T0, Th.Term.T2(), eT)}
    case Th.Typed.rfl{+a, +b, +A, c, +et, +eT}:
      Th.Typed.rfl{E(a, ks), E(b, ks), E(A, ks), F.convs(ds, ks, hw, a, b, c), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), t, Bk.Term.Rfl{}, et), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), T0, Bk.Term.Eql{a, b, A}, eT)}
    case Th.Typed.rwt{+e, +P0, +f, +a, +b, +A, pe, pP, pt, pf, +et}:
      Th.Typed.rwt{E(e, ks), E(P0, ks), E(f, ks), E(a, ks), E(b, ks), E(A, ks), typed(ds, ks, hw, G, e, Bk.Term.Eql{a, b, A}, pe, H0, eH), (%O.ups(a, ks) : Th.Typed<ds, Con{Bk.Term.Eql{_, Bk.Term.Var{0n}, Th.Term.up(E(A, ks))}, Con{E(A, ks), Es(G, ks)}}, E(P0, ks), Th.Term.T1()>; (%O.ups(A, ks) : Th.Typed<ds, Con{Bk.Term.Eql{E(Th.Term.up(a), ks), Bk.Term.Var{0n}, _}, Con{E(A, ks), Es(G, ks)}}, E(P0, ks), Th.Term.T1()>; typed(ds, ks, hw, Con{Bk.Term.Eql{Th.Term.up(a), Bk.Term.Var{0n}, Th.Term.up(A)}, Con{A, G}}, P0, Th.Term.T1(), pP, Con{Bk.Term.Eql{Th.Term.up(a), Bk.Term.Var{0n}, Th.Term.up(A)}, Con{A, H0}}, Equal.cong(List<&2, Bk.Term>, List<&2, Bk.Term>, g => Con{Bk.Term.Eql{Th.Term.up(a), Bk.Term.Var{0n}, Th.Term.up(A)}, Con{A, g}}, H0, G, eH)))), (%O.ups(e, ks) : Th.Fits<ds, Ev.Term.inst(Ev.Term.inst(E(P0, ks), _), E(b, ks)), E(T0, ks)>; (%twice(P0, Th.Term.up(e), b, ks) : Th.Fits<ds, _, E(T0, ks)>; F.fits(ds, ks, hw, Ev.Term.inst(Ev.Term.inst(P0, Th.Term.up(e)), b), T0, pt))), (%twice(P0, Bk.Term.Rfl{}, a, ks) : Th.Typed<ds, Es(G, ks), E(f, ks), _>; typed(ds, ks, hw, G, f, Ev.Term.inst(Ev.Term.inst(P0, Bk.Term.Rfl{}), a), pf, H0, eH)), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), t, Bk.Term.Rwt{e, P0, f}, et)}
    case Th.Typed.conv{+U0, p1, c}:
      Th.Typed.conv{E(U0, ks), typed(ds, ks, hw, G, t, U0, p1, H0, eH), F.fits(ds, ks, hw, U0, T0, c)}

# a closed typing with names of the part only
def typed_in(+ds: W.Defs(), +ks: W.Names(), +hw: {Sl.Defs.within(D.Defs.keep(ds, ks), ks) == True{} : Bool}, +t: Bk.Term, +T0: Bk.Term, +ht: {Sl.Term.within(t, ks) == True{} : Bool}, +hT: {Sl.Term.within(T0, ks) == True{} : Bool}, p: Th.Typed<D.Defs.keep(ds, ks), Nil{}, t, T0>) -> Th.Typed<ds, Nil{}, t, T0>:
  %Hi.E.same(t, ks, ht) : Th.Typed<ds, Nil{}, _, T0>
  %Hi.E.same(T0, ks, hT) : Th.Typed<ds, Nil{}, E(t, ks), _>
  typed(ds, ks, hw, Nil{}, t, T0, p, Nil{}, {==})

def Def.In(d: Bk.Def, +ks: W.Names()) -> Bool:
  match d:
    case Bk.Def{_, T, v, _}:
      Bool.and(Sl.Term.within(T, ks), Sl.Term.within(v, ks))

def def_in(-d: Bk.Def, -d2: Bk.Def, -ks: W.Names(), hd: {Def.In(d, ks) == True{} : Bool}, ed: {d == d2 : Bk.Def}) -> {Def.In(d2, ks) == True{} : Bool}:
  %ed : {Def.In(_, ks) == True{} : Bool}
  hd

# a def that is typed in the closed part, and names only defs of it, is typed in the book
def def_typed(+ds: W.Defs(), +ks: W.Names(), +hw: {Sl.Defs.within(D.Defs.keep(ds, ks), ks) == True{} : Bool}, -d: Bk.Def, +hd: {Def.In(d, ks) == True{} : Bool}, p: Th.Def.Typed<D.Defs.keep(ds, ks), d>) -> Th.Def.Typed<ds, d>:
  match p:
    case Th.Def.Typed{+k, +T, +v, +o, pT, pv, ec, +ed}:
      +hh = def_in(d, Bk.Def{k, T, v, o}, ks, hd, ed)
      Th.Def.Typed{k, T, v, o, typed_in(ds, ks, hw, T, Th.Term.T1(), K.and.l(Sl.Term.within(T, ks), Sl.Term.within(v, ks), hh), {==}, pT),
        typed_in(ds, ks, hw, v, T, K.and.r(Sl.Term.within(T, ks), Sl.Term.within(v, ks), hh), K.and.l(Sl.Term.within(T, ks), Sl.Term.within(v, ks), hh), pv), ec, ed}
