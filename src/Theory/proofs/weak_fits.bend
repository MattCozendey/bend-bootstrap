import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Solver/spec.bend as D
import ../../Solver/Core/solver_laws.bend as Sl
import ../../Compiler/shared/wasm/kit.bend as K
import ../impl.bend as Th
import ../../Shared/shared.bend as Sd
import ./meta_par.bend as MP
import ./meta_fits.bend as MF
import ./meta_subst.bend as MS
import ./part_book.bend as Pb
import ./par.bend as P
import ./weak_rel.bend as W
import ./weak_hide.bend as Hi
import ./weak_view.bend as V
import ./weak_ops.bend as O
import ./weak_fwd.bend as Fw
import ./weak_back.bend as Bw
import ./weak_flip.bend as Fl

# Conversion and fitting, from a closed part to the book
# ======================================================
#
# Each term gets the inert Efq for each name outside ks (O.E). The rule Fits.typ holds a function over all
# substitutions, and the book has more terms than the part: `above` gives the function of the part the
# substitution with the new names unfolded as many deep as the conversion has steps.

def E(t: Bk.Term, ks: W.Names()) -> Bk.Term:
  Hi.E(t, ks)

def stay(-ds: W.Defs(), +ks: W.Names(), -t: Bk.Term, -u: Bk.Term, +c: Bk.Term, et: {t == c : Bk.Term}, eu: {u == c : Bk.Term}) -> Th.Par<ds, E(t, ks), E(u, ks)>:
  %Equal.sym(Bk.Term, t, c, et) : Th.Par<ds, E(_, ks), E(u, ks)>
  %Equal.sym(Bk.Term, u, c, eu) : Th.Par<ds, E(c, ks), E(_, ks)>
  P.refl(ds, E(c, ks))

def delta.g(+ds: W.Defs(), +ks: W.Names(), +hw: {Sl.Defs.within(D.Defs.keep(ds, ks), ks) == True{} : Bool}, -u: Bk.Term, +u1: Bk.Term, +e1: {u1 == u : Bk.Term}, -t: Bk.Term, +k: W.Name(), +nm: W.Name(), +T: Bk.Term, +o: Bool, +eg: {Ev.Book.get(D.Defs.keep(ds, ks), k) == Some{Bk.Def{nm, T, u1, o}} : Maybe<Bk.Def>}, +ec: {Th.Term.is_closed(u1, 0n) == True{} : Bool}, +et: {t == Bk.Term.Ref{k} : Bk.Term}) -> Th.Par<ds, E(t, ks), E(u, ks)>:
  %e1 : Th.Par<ds, E(t, ks), E(_, ks)>
  %Equal.sym(Bk.Term, E(u1, ks), u1, Hi.E.same(u1, ks, K.and.r(Sl.Term.within(T, ks), Sl.Term.within(u1, ks), V.in_def(ds, ks, k, nm, T, u1, o, hw, eg)))) : Th.Par<ds, E(t, ks), _>
  Th.Par.delta{k, nm, T, o, Pb.get_part(ds, ks, k, Bk.Def{nm, T, u1, o}, eg), ec, Equal.trans(Bk.Term, E(t, ks), E(Bk.Term.Ref{k}, ks), Bk.Term.Ref{k}, Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), t, Bk.Term.Ref{k}, et),
    (%Equal.sym(Bool, Th.Names.has(ks, k), True{}, Pb.get_has(ds, ks, k, Bk.Def{nm, T, u1, o}, eg)) : {Hi.E.ref(_, k) == Bk.Term.Ref{k} : Bk.Term}; {==}))}

def delta(+ds: W.Defs(), +ks: W.Names(), +hw: {Sl.Defs.within(D.Defs.keep(ds, ks), ks) == True{} : Bool}, -u: Bk.Term, g: MP.Got<u>, -t: Bk.Term, +k: W.Name(), +nm: W.Name(), +T: Bk.Term, +o: Bool, +eg: {Ev.Book.get(D.Defs.keep(ds, ks), k) == Some{Bk.Def{nm, T, u, o}} : Maybe<Bk.Def>}, +ec: {Th.Term.is_closed(u, 0n) == True{} : Bool}, +et: {t == Bk.Term.Ref{k} : Bk.Term}) -> Th.Par<ds, E(t, ks), E(u, ks)>:
  match g:
    case MP.Got{+u1, +e1}:
      delta.g(ds, ks, hw, u, u1, e1, t, k, nm, T, o, (%Equal.sym(Bk.Term, u1, u, e1) : {Ev.Book.get(D.Defs.keep(ds, ks), k) == Some{Bk.Def{nm, T, _, o}} : Maybe<Bk.Def>}; eg), (%Equal.sym(Bk.Term, u1, u, e1) : {Th.Term.is_closed(_, 0n) == True{} : Bool}; ec), et)

# a step
def step(+ds: W.Defs(), +ks: W.Names(), +hw: {Sl.Defs.within(D.Defs.keep(ds, ks), ks) == True{} : Bool}, -t: Bk.Term, -u: Bk.Term, s0: MP.Step<D.Defs.keep(ds, ks), t, u>) -> Th.Par<ds, E(t, ks), E(u, ks)>:
  match s0:
    case MP.Step.var{+i, et, eu}:
      stay(ds, ks, t, u, Bk.Term.Var{i}, et, eu)
    case MP.Step.enu{+ns, et, eu}:
      stay(ds, ks, t, u, Bk.Term.Enu{ns}, et, eu)
    case MP.Step.lab{+k, et, eu}:
      stay(ds, ks, t, u, Bk.Term.Lab{k}, et, eu)
    case MP.Step.rfl{et, eu}:
      stay(ds, ks, t, u, Bk.Term.Rfl{}, et, eu)
    case MP.Step.efq{et, eu}:
      stay(ds, ks, t, u, Bk.Term.Efq{}, et, eu)
    case MP.Step.ref{+k, et, eu}:
      stay(ds, ks, t, u, Bk.Term.Ref{k}, et, eu)
    case MP.Step.ann{+x, +x2, +T, +T2, px, pT, +et, +eu}:
      Th.Par.ann{E(x, ks), E(x2, ks), E(T, ks), E(T2, ks), step(ds, ks, hw, x, x2, px), step(ds, ks, hw, T, T2, pT), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), t, Bk.Term.Ann{x, T}, et), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), u, Bk.Term.Ann{x2, T2}, eu)}
    case MP.Step.lett{+q0, +v, +v2, +f, +f2, pv, pf, +et, +eu}:
      Th.Par.lett{q0, E(v, ks), E(v2, ks), E(f, ks), E(f2, ks), step(ds, ks, hw, v, v2, pv), step(ds, ks, hw, f, f2, pf), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), t, Bk.Term.Let{q0, v, f}, et), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), u, Bk.Term.Let{q0, v2, f2}, eu)}
    case MP.Step.typ{+g, +g2, pg, +et, +eu}:
      Th.Par.typ{E(g, ks), E(g2, ks), step(ds, ks, hw, g, g2, pg), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), t, Bk.Term.Typ{g}, et), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), u, Bk.Term.Typ{g2}, eu)}
    case MP.Step.min{+a, +a2, +b, +b2, pa, pb, +et, +eu}:
      Th.Par.min{E(a, ks), E(a2, ks), E(b, ks), E(b2, ks), step(ds, ks, hw, a, a2, pa), step(ds, ks, hw, b, b2, pb), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), t, Bk.Term.Min{a, b}, et), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), u, Bk.Term.Min{a2, b2}, eu)}
    case MP.Step.all{+q0, +A, +A2, +B, +B2, pA, pB, +et, +eu}:
      Th.Par.all{q0, E(A, ks), E(A2, ks), E(B, ks), E(B2, ks), step(ds, ks, hw, A, A2, pA), step(ds, ks, hw, B, B2, pB), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), t, Bk.Term.All{q0, A, B}, et), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), u, Bk.Term.All{q0, A2, B2}, eu)}
    case MP.Step.lam{+q0, +p, +f, +f2, pf, ep, +et, +eu}:
      Th.Par.lam{q0, p, E(f, ks), E(f2, ks), step(ds, ks, hw, f, f2, pf), ep, Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), t, Bk.Term.Lam{q0, f}, et), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), u, Bk.Term.Lam{p, f2}, eu)}
    case MP.Step.app{+q0, +f, +f2, +x, +x2, pf, px, +et, +eu}:
      Th.Par.app{q0, E(f, ks), E(f2, ks), E(x, ks), E(x2, ks), step(ds, ks, hw, f, f2, pf), step(ds, ks, hw, x, x2, px), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), t, Bk.Term.App{q0, f, x}, et), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), u, Bk.Term.App{q0, f2, x2}, eu)}
    case MP.Step.sig{+q0, +A, +A2, +B, +B2, pA, pB, +et, +eu}:
      Th.Par.sig{q0, E(A, ks), E(A2, ks), E(B, ks), E(B2, ks), step(ds, ks, hw, A, A2, pA), step(ds, ks, hw, B, B2, pB), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), t, Bk.Term.Sig{q0, A, B}, et), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), u, Bk.Term.Sig{q0, A2, B2}, eu)}
    case MP.Step.tup{+q0, +a, +a2, +b, +b2, pa, pb, +et, +eu}:
      Th.Par.tup{q0, E(a, ks), E(a2, ks), E(b, ks), E(b2, ks), step(ds, ks, hw, a, a2, pa), step(ds, ks, hw, b, b2, pb), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), t, Bk.Term.Tup{q0, a, b}, et), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), u, Bk.Term.Tup{q0, a2, b2}, eu)}
    case MP.Step.prj{+h, +h2, ph, +et, +eu}:
      Th.Par.prj{E(h, ks), E(h2, ks), step(ds, ks, hw, h, h2, ph), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), t, Bk.Term.Prj{h}, et), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), u, Bk.Term.Prj{h2}, eu)}
    case MP.Step.mat{+k, +h, +h2, +m, +m2, ph, pm, +et, +eu}:
      Th.Par.mat{k, E(h, ks), E(h2, ks), E(m, ks), E(m2, ks), step(ds, ks, hw, h, h2, ph), step(ds, ks, hw, m, m2, pm), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), t, Bk.Term.Mat{k, h, m}, et), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), u, Bk.Term.Mat{k, h2, m2}, eu)}
    case MP.Step.eql{+a, +a2, +b, +b2, +T, +T2, pa, pb, pT, +et, +eu}:
      Th.Par.eql{E(a, ks), E(a2, ks), E(b, ks), E(b2, ks), E(T, ks), E(T2, ks), step(ds, ks, hw, a, a2, pa), step(ds, ks, hw, b, b2, pb), step(ds, ks, hw, T, T2, pT), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), t, Bk.Term.Eql{a, b, T}, et), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), u, Bk.Term.Eql{a2, b2, T2}, eu)}
    case MP.Step.rwt{+e, +e2, +P, +P2, +f, +f2, pe, pP, pf, +et, +eu}:
      Th.Par.rwt{E(e, ks), E(e2, ks), E(P, ks), E(P2, ks), E(f, ks), E(f2, ks), step(ds, ks, hw, e, e2, pe), step(ds, ks, hw, P, P2, pP), step(ds, ks, hw, f, f2, pf), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), t, Bk.Term.Rwt{e, P, f}, et), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), u, Bk.Term.Rwt{e2, P2, f2}, eu)}
    case MP.Step.delta{+k, +nm, +T, +o, +eg, +ec, +et}:
      delta(ds, ks, hw, u, MP.Got.of(u, Ev.Book.get(D.Defs.keep(ds, ks), k), nm, T, o, eg), t, k, nm, T, o, eg, ec, et)
    case MP.Step.unann{+x, +T, px, +et}:
      Th.Par.unann{E(x, ks), E(T, ks), step(ds, ks, hw, x, u, px), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), t, Bk.Term.Ann{x, T}, et)}
    case MP.Step.unlet{+q0, +v, +v2, +f, +f2, pv, pf, +et, +eu}:
      Th.Par.unlet{q0, E(v, ks), E(v2, ks), E(f, ks), E(f2, ks), step(ds, ks, hw, v, v2, pv), step(ds, ks, hw, f, f2, pf), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), t, Bk.Term.Let{q0, v, f}, et), Equal.trans(Bk.Term, E(u, ks), E(Ev.Term.inst(f2, v2), ks), Ev.Term.inst(E(f2, ks), E(v2, ks)), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), u, Ev.Term.inst(f2, v2), eu), O.insts(f2, v2, ks))}
    case MP.Step.beta{+q0, +p, +f, +f2, +x, +x2, pf, px, +et, +eu}:
      Th.Par.beta{q0, p, E(f, ks), E(f2, ks), E(x, ks), E(x2, ks), step(ds, ks, hw, f, f2, pf), step(ds, ks, hw, x, x2, px), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), t, Bk.Term.App{q0, Bk.Term.Lam{p, f}, x}, et), Equal.trans(Bk.Term, E(u, ks), E(Ev.Term.inst(f2, x2), ks), Ev.Term.inst(E(f2, ks), E(x2, ks)), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), u, Ev.Term.inst(f2, x2), eu), O.insts(f2, x2, ks))}
    case MP.Step.split{+q0, +r, +h, +h2, +a, +a2, +b, +b2, ph, pa, pb, +et, +eu}:
      Th.Par.split{q0, r, E(h, ks), E(h2, ks), E(a, ks), E(a2, ks), E(b, ks), E(b2, ks), step(ds, ks, hw, h, h2, ph), step(ds, ks, hw, a, a2, pa), step(ds, ks, hw, b, b2, pb), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), t, Bk.Term.App{q0, Bk.Term.Prj{h}, Bk.Term.Tup{r, a, b}}, et), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), u, Bk.Term.App{q0, Bk.Term.App{Ev.Quan.fld(r, q0), h2, a2}, b2}, eu)}
    case MP.Step.hit{+q0, +k, +h, +m, ph, +et}:
      Th.Par.hit{q0, k, E(h, ks), E(m, ks), step(ds, ks, hw, h, u, ph), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), t, Bk.Term.App{q0, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{k}}, et)}
    case MP.Step.miss{+q0, +j, +k, +h, +m, +m2, pm, +ne, +et, +eu}:
      Th.Par.miss{q0, j, k, E(h, ks), E(m, ks), E(m2, ks), step(ds, ks, hw, m, m2, pm), ne, Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), t, Bk.Term.App{q0, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}}, et), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), u, Bk.Term.App{q0, m2, Bk.Term.Lab{j}}, eu)}
    case MP.Step.cast{+P0, +f, pf, +et}:
      Th.Par.cast{E(P0, ks), E(f, ks), step(ds, ks, hw, f, u, pf), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), t, Bk.Term.Rwt{Bk.Term.Rfl{}, P0, f}, et)}
    case MP.Step.meet{+a, +a2, +b, +b2, pa, pb, +et, +eu}:
      Th.Par.meet{E(a, ks), E(a2, ks), E(b, ks), E(b2, ks), step(ds, ks, hw, a, a2, pa), step(ds, ks, hw, b, b2, pb), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), t, Bk.Term.Min{a, b}, et), Equal.trans(Bk.Term, E(u, ks), E(Th.Term.qmin(a2, b2), ks), Th.Term.qmin(E(a2, ks), E(b2, ks)), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), u, Th.Term.qmin(a2, b2), eu), O.qmins(a2, b2, ks))}

def run(+ds: W.Defs(), +ks: W.Names(), +hw: {Sl.Defs.within(D.Defs.keep(ds, ks), ks) == True{} : Bool}, -t: Bk.Term, -u: Bk.Term, r: MF.Run<D.Defs.keep(ds, ks), t, u>) -> Th.Pars<ds, E(t, ks), E(u, ks)>:
  match r:
    case MF.Run.refl{e}:
      Th.Pars.refl{Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), t, u, e)}
    case MF.Run.step{+m, p, rest}:
      Th.Pars.step{E(m, ks), step(ds, ks, hw, t, m, p), run(ds, ks, hw, m, u, rest)}

def convs(+ds: W.Defs(), +ks: W.Names(), +hw: {Sl.Defs.within(D.Defs.keep(ds, ks), ks) == True{} : Bool}, -a: Bk.Term, -b: Bk.Term, c: Th.Conv<D.Defs.keep(ds, ks), a, b>) -> Th.Conv<ds, E(a, ks), E(b, ks)>:
  match c:
    case Th.Conv{+m, pa, pb}:
      Th.Conv{E(m, ks), run(ds, ks, hw, a, m, MF.Run.of(D.Defs.keep(ds, ks), a, m, pa)), run(ds, ks, hw, b, m, MF.Run.of(D.Defs.keep(ds, ks), b, m, pb))}

# Above
# -----

def of_lab(-ds: W.Defs(), +a: Bk.Term, p: Th.Pars<ds, a, Th.Term.quan(Bk.Quan.Q2{})>) -> Th.Conv<ds, a, Th.Term.quan(Bk.Quan.Q2{})>:
  Th.Conv{Th.Term.quan(Bk.Quan.Q2{}), p, Th.Pars.refl{{==}}}

# w steps to the label in the part
def ahead(+ds: W.Defs(), +ks: W.Names(), +w: Bk.Term, h: Fw.Aheads<ds, ks, Th.Term.quan(Bk.Quan.Q2{}), w>) -> Th.Conv<D.Defs.keep(ds, ks), w, Th.Term.quan(Bk.Quan.Q2{})>:
  match h:
    case Fw.Aheads{+w2, p, r}:
      of_lab(D.Defs.keep(ds, ks), w, (%V.view(ds, ks, 0n, Bk.Term.Lab{Ev.Quan.name(Bk.Quan.Q2{})}, w2, r) : Th.Pars<D.Defs.keep(ds, ks), w, _>; MF.Run.pars(D.Defs.keep(ds, ks), w, w2, p)))

# t steps to the label in the book
def behind(+ds: W.Defs(), +ks: W.Names(), +t: Bk.Term, h: Fl.Behind<ds, ks, t, Th.Term.quan(Bk.Quan.Q2{})>) -> Th.Conv<ds, t, Th.Term.quan(Bk.Quan.Q2{})>:
  match h:
    case Fl.Behind{+t2, p, r}:
      of_lab(ds, t, P.trans(ds, t, t2, Th.Term.quan(Bk.Quan.Q2{}), p, Fl.flip(ds, ks, t2, Bk.Term.Lab{Ev.Quan.name(Bk.Quan.Q2{})}, r)))

def above.cut(+ds: W.Defs(), +ks: W.Names(), +hw: {Sl.Defs.within(D.Defs.keep(ds, ks), ks) == True{} : Bool}, +g: Bk.Term, +h: Bk.Term, f: MF.Above(D.Defs.keep(ds, ks), g, h), +e: List<&2, Bk.Term>, +r: MF.Run<ds, Ev.Term.subst(E(h, ks), e, 0n), Th.Term.quan(Bk.Quan.Q2{})>, c: Hi.Cuts<ds, ks, Fw.Len(ds, Ev.Term.subst(E(h, ks), e, 0n), Th.Term.quan(Bk.Quan.Q2{}), r), e>) -> Th.Conv<ds, Ev.Term.subst(E(g, ks), e, 0n), Th.Term.quan(Bk.Quan.Q2{})>:
  match c:
    case Hi.Cuts{+e2, +us}:
      behind(ds, ks, Ev.Term.subst(E(g, ks), e, 0n), Bw.backs(ds, ks, hw, Ev.Term.subst(g, e2, 0n), Th.Term.quan(Bk.Quan.Q2{}),
        MF.Run.of(D.Defs.keep(ds, ks), Ev.Term.subst(g, e2, 0n), Th.Term.quan(Bk.Quan.Q2{}), MF.conv_lab(D.Defs.keep(ds, ks), Ev.Term.subst(g, e2, 0n), Ev.Quan.name(Bk.Quan.Q2{}),
          f(e2, ahead(ds, ks, Ev.Term.subst(h, e2, 0n), Fw.fwds(ds, ks, hw, Ev.Term.subst(E(h, ks), e, 0n), Th.Term.quan(Bk.Quan.Q2{}), r, Ev.Term.subst(h, e2, 0n),
            W.substs(ds, ks, Fw.Len(ds, Ev.Term.subst(E(h, ks), e, 0n), Th.Term.quan(Bk.Quan.Q2{}), r), E(h, ks), h, Hi.hide(h, ds, ks, Fw.Len(ds, Ev.Term.subst(E(h, ks), e, 0n), Th.Term.quan(Bk.Quan.Q2{}), r)), e, e2, us, 0n)))))),
        Ev.Term.subst(E(g, ks), e, 0n),
        W.ground(ds, ks, Fw.Len(ds, Ev.Term.subst(E(h, ks), e, 0n), Th.Term.quan(Bk.Quan.Q2{}), r), Ev.Term.subst(E(g, ks), e, 0n), Ev.Term.subst(g, e2, 0n),
          W.substs(ds, ks, Fw.Len(ds, Ev.Term.subst(E(h, ks), e, 0n), Th.Term.quan(Bk.Quan.Q2{}), r), E(g, ks), g, Hi.hide(g, ds, ks, Fw.Len(ds, Ev.Term.subst(E(h, ks), e, 0n), Th.Term.quan(Bk.Quan.Q2{}), r)), e, e2, us, 0n))))

def above.run(+ds: W.Defs(), +ks: W.Names(), +hw: {Sl.Defs.within(D.Defs.keep(ds, ks), ks) == True{} : Bool}, +g: Bk.Term, +h: Bk.Term, f: MF.Above(D.Defs.keep(ds, ks), g, h), +e: List<&2, Bk.Term>, +r: MF.Run<ds, Ev.Term.subst(E(h, ks), e, 0n), Th.Term.quan(Bk.Quan.Q2{})>) -> Th.Conv<ds, Ev.Term.subst(E(g, ks), e, 0n), Th.Term.quan(Bk.Quan.Q2{})>:
  above.cut(ds, ks, hw, g, h, f, e, r, Hi.cuts(e, ds, ks, Fw.Len(ds, Ev.Term.subst(E(h, ks), e, 0n), Th.Term.quan(Bk.Quan.Q2{}), r)))

def above(+ds: W.Defs(), +ks: W.Names(), +hw: {Sl.Defs.within(D.Defs.keep(ds, ks), ks) == True{} : Bool}, +g: Bk.Term, +h: Bk.Term, f: MF.Above(D.Defs.keep(ds, ks), g, h)) -> MF.Above(ds, E(g, ks), E(h, ks)):
  e0 => c => (+e = e0; above.run(ds, ks, hw, g, h, f, e, MF.Run.of(ds, Ev.Term.subst(E(h, ks), e, 0n), Th.Term.quan(Bk.Quan.Q2{}), MF.conv_lab(ds, Ev.Term.subst(E(h, ks), e, 0n), Ev.Quan.name(Bk.Quan.Q2{}), c))))

# U fits T in the part: so it does in the book
def fits(+ds: W.Defs(), +ks: W.Names(), +hw: {Sl.Defs.within(D.Defs.keep(ds, ks), ks) == True{} : Bool}, -U0: Bk.Term, -T0: Bk.Term, p: Th.Fits<D.Defs.keep(ds, ks), U0, T0>) -> Th.Fits<ds, E(U0, ks), E(T0, ks)>:
  match p:
    case Th.Fits.conv{c}:
      Th.Fits.conv{convs(ds, ks, hw, U0, T0, c)}
    case Th.Fits.typ{+g, +h, f, eU, eT}:
      Th.Fits.typ{E(g, ks), E(h, ks), above(ds, ks, hw, g, h, f), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), U0, Bk.Term.Typ{g}, eU), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), T0, Bk.Term.Typ{h}, eT)}
    case Th.Fits.enu{+ns, +js, es, eU, eT}:
      Th.Fits.enu{ns, js, es, Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), U0, Bk.Term.Enu{ns}, eU), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), T0, Bk.Term.Enu{js}, eT)}
    case Th.Fits.all{+q0, +A, +B, +G, +J, pA, pB, eU, eT}:
      Th.Fits.all{q0, E(A, ks), E(B, ks), E(G, ks), E(J, ks), fits(ds, ks, hw, G, A, pA), fits(ds, ks, hw, B, J, pB), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), U0, Bk.Term.All{q0, A, B}, eU), Equal.cong(Bk.Term, Bk.Term, s => E(s, ks), T0, Bk.Term.All{q0, G, J}, eT)}
    case Th.Fits.trans{+M, p1, p2}:
      Th.Fits.trans{E(M, ks), fits(ds, ks, hw, U0, M, p1), fits(ds, ks, hw, M, T0, p2)}
