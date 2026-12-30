import Base
import ../../Book/impl.bend as Bk
import ../../Book/proofs/view_term.bend as Vt
import ../../Eval/impl.bend as Ev
import ../../Solver/spec.bend as D
import ../../Solver/Core/solver_laws.bend as Sl
import ../../Shared/proofs/kit.bend as K
import ../impl.bend as Th
import ./part_book.bend as Pb
import ./weak_rel.bend as W

# What a typed term names
# =======================
#
# Each name in a term that is typed in a part of a book has a def in the part.

# a substitution takes no name away
def before(t: Bk.Term, +y0: List<&2, Bk.Term>, +d: Nat, +ks: W.Names(), +h_: {Sl.Term.within(Ev.Term.subst(t, y0, d), ks) == True{} : Bool}) -> {Sl.Term.within(t, ks) == True{} : Bool}:
  Vt.term.bool_imp(~K.P2(List<&2, Bk.Term>, W.Names()), ~(_ => Unit), ~Nat, ~False{}, ~False{}, ~Nat.add,
    ~(p => d0 => s => Sl.Term.within(Ev.Term.subst(s, K.p2.fst(List<&2, Bk.Term>, W.Names(), p), d0), K.p2.snd(List<&2, Bk.Term>, W.Names(), p))),
    ~(p => _ => s => Sl.Term.within(s, K.p2.snd(List<&2, Bk.Term>, W.Names(), p))),
    ~(p => d0 => i => Sl.Term.within(Ev.Term.lift(K.p2.fst(List<&2, Bk.Term>, W.Names(), p), d0, i), K.p2.snd(List<&2, Bk.Term>, W.Names(), p))),
    ~(_ => _ => _ => True{}),
    ~(p => _ => k => Th.Names.has(K.p2.snd(List<&2, Bk.Term>, W.Names(), p), k)),
    ~(p => _ => k => Th.Names.has(K.p2.snd(List<&2, Bk.Term>, W.Names(), p), k)),
    ~(+p => _ => +d0 => +i => +hp => Equal.sym(Bool, Sl.Term.within(Ev.Term.lift(K.p2.fst(List<&2, Bk.Term>, W.Names(), p), d0, i), K.p2.snd(List<&2, Bk.Term>, W.Names(), p)), True{}, hp)), ~(_ => _ => _ => _ => _ => {==}),
    t, (y0, ks), Unit{}, d, h_, {==}, {==})

def names(+ds: W.Defs(), +ks: W.Names(), -G: List<&2, Bk.Term>, -t: Bk.Term, -T0: Bk.Term, p0: Th.Typed<D.Defs.keep(ds, ks), G, t, T0>) -> {Sl.Term.within(t, ks) == True{} : Bool}:
  match p0:
    case Th.Typed.var{+i, A, eg, et, eT}: %Equal.sym(Bk.Term, t, Bk.Term.Var{i}, et) : {Sl.Term.within(_, ks) == True{} : Bool}; {==}
    case Th.Typed.ref{+k, +nm, +J, +v, +o, e, eg, et, eT}: %Equal.sym(Bk.Term, t, Bk.Term.Ref{k}, et) : {Sl.Term.within(_, ks) == True{} : Bool}; Pb.get_has(ds, ks, k, Bk.Def{nm, J, v, o}, eg)
    case Th.Typed.ann{+x, pT, px, et}: %Equal.sym(Bk.Term, t, Bk.Term.Ann{x, T0}, et) : {Sl.Term.within(_, ks) == True{} : Bool}; K.and.i(Sl.Term.within(x, ks), Sl.Term.within(T0, ks), names(ds, ks, G, x, T0, px), names(ds, ks, G, T0, Th.Term.T1(), pT))
    case Th.Typed.lett{+q0, +v, +V0, +f, pv, pd, pf, et}: %Equal.sym(Bk.Term, t, Bk.Term.Let{q0, v, f}, et) : {Sl.Term.within(_, ks) == True{} : Bool}; K.and.i(Sl.Term.within(v, ks), Sl.Term.within(f, ks), names(ds, ks, G, v, V0, pv), before(f, Con{v, Nil{}}, 0n, ks, names(ds, ks, G, Ev.Term.inst(f, v), T0, pf)))
    case Th.Typed.typ{+g, pq, et, eT}: %Equal.sym(Bk.Term, t, Bk.Term.Typ{g}, et) : {Sl.Term.within(_, ks) == True{} : Bool}; names(ds, ks, G, g, Bk.Term.Enu{Th.Names.quans()}, pq)
    case Th.Typed.min{+a, +b, pa, pb, et, eT}: %Equal.sym(Bk.Term, t, Bk.Term.Min{a, b}, et) : {Sl.Term.within(_, ks) == True{} : Bool}; K.and.i(Sl.Term.within(a, ks), Sl.Term.within(b, ks), names(ds, ks, G, a, Bk.Term.Enu{Th.Names.quans()}, pa), names(ds, ks, G, b, Bk.Term.Enu{Th.Names.quans()}, pb))
    case Th.Typed.all{+q0, +A, +B, pA, pB, et, eT}: %Equal.sym(Bk.Term, t, Bk.Term.All{q0, A, B}, et) : {Sl.Term.within(_, ks) == True{} : Bool}; K.and.i(Sl.Term.within(A, ks), Sl.Term.within(B, ks), names(ds, ks, G, A, Th.Term.kindof(q0, Th.Term.T1()), pA), names(ds, ks, Con{A, G}, B, Th.Term.T1(), pB))
    case Th.Typed.lam{+q0, +p, +A, +B, +f, el, pd, pf, et, eT}: %Equal.sym(Bk.Term, t, Bk.Term.Lam{q0, f}, et) : {Sl.Term.within(_, ks) == True{} : Bool}; names(ds, ks, Con{A, G}, f, B, pf)
    case Th.Typed.app{+q0, +f, +x, +A, +B, pf, px, et, eT}: %Equal.sym(Bk.Term, t, Bk.Term.App{q0, f, x}, et) : {Sl.Term.within(_, ks) == True{} : Bool}; K.and.i(Sl.Term.within(f, ks), Sl.Term.within(x, ks), names(ds, ks, G, f, Bk.Term.All{q0, A, B}, pf), names(ds, ks, G, x, A, px))
    case Th.Typed.sig{+q0, +A, +B, +g, pA, pB, et, eT}: %Equal.sym(Bk.Term, t, Bk.Term.Sig{q0, A, B}, et) : {Sl.Term.within(_, ks) == True{} : Bool}; K.and.i(Sl.Term.within(A, ks), Sl.Term.within(B, ks), names(ds, ks, G, A, Th.Term.kindof(q0, Bk.Term.Typ{g}), pA), names(ds, ks, Con{A, G}, B, Bk.Term.Typ{Th.Term.up(g)}, pB))
    case Th.Typed.tup{+q0, +a, +b, +A, +B, pa, pb, et, eT}: %Equal.sym(Bk.Term, t, Bk.Term.Tup{q0, a, b}, et) : {Sl.Term.within(_, ks) == True{} : Bool}; K.and.i(Sl.Term.within(a, ks), Sl.Term.within(b, ks), names(ds, ks, G, a, A, pa), names(ds, ks, G, b, Ev.Term.inst(B, a), pb))
    case Th.Typed.prj{+q0, +r, +h, +A, +B, +P0, el, ph, et, eT}: %Equal.sym(Bk.Term, t, Bk.Term.Prj{h}, et) : {Sl.Term.within(_, ks) == True{} : Bool}; names(ds, ks, G, h, Bk.Term.All{Ev.Quan.fld(r, q0), A, Bk.Term.All{q0, B, Th.Term.at_pair(r, P0)}}, ph)
    case Th.Typed.enu{+ns, et, eT}: %Equal.sym(Bk.Term, t, Bk.Term.Enu{ns}, et) : {Sl.Term.within(_, ks) == True{} : Bool}; {==}
    case Th.Typed.lab{+k, +ns, ek, et, eT}: %Equal.sym(Bk.Term, t, Bk.Term.Lab{k}, et) : {Sl.Term.within(_, ks) == True{} : Bool}; {==}
    case Th.Typed.mat{+q0, +k, +ns, +h, +m, +P0, el, ek, ph, pm, et, eT}: %Equal.sym(Bk.Term, t, Bk.Term.Mat{k, h, m}, et) : {Sl.Term.within(_, ks) == True{} : Bool}; K.and.i(Sl.Term.within(h, ks), Sl.Term.within(m, ks), names(ds, ks, G, h, Ev.Term.inst(P0, Bk.Term.Lab{k}), ph), names(ds, ks, G, m, Bk.Term.All{q0, Bk.Term.Enu{Th.Names.erase(ns, k)}, P0}, pm))
    case Th.Typed.efq{q0, P0, el, et, eT}: %Equal.sym(Bk.Term, t, Bk.Term.Efq{}, et) : {Sl.Term.within(_, ks) == True{} : Bool}; {==}
    case Th.Typed.eql{+a, +b, +A, pA, pa, pb, et, eT}: %Equal.sym(Bk.Term, t, Bk.Term.Eql{a, b, A}, et) : {Sl.Term.within(_, ks) == True{} : Bool}; W.and3(Sl.Term.within(a, ks), Sl.Term.within(b, ks), Sl.Term.within(A, ks), names(ds, ks, G, a, A, pa), names(ds, ks, G, b, A, pb), names(ds, ks, G, A, Th.Term.T1(), pA))
    case Th.Typed.rfl{a, b, A, c, et, eT}: %Equal.sym(Bk.Term, t, Bk.Term.Rfl{}, et) : {Sl.Term.within(_, ks) == True{} : Bool}; {==}
    case Th.Typed.rwt{+e, +P0, +f, +a, +b, +A, pe, pP, pt, pf, et}: %Equal.sym(Bk.Term, t, Bk.Term.Rwt{e, P0, f}, et) : {Sl.Term.within(_, ks) == True{} : Bool}; W.and3(Sl.Term.within(e, ks), Sl.Term.within(P0, ks), Sl.Term.within(f, ks), names(ds, ks, G, e, Bk.Term.Eql{a, b, A}, pe), names(ds, ks, Con{Bk.Term.Eql{Th.Term.up(a), Bk.Term.Var{0n}, Th.Term.up(A)}, Con{A, G}}, P0, Th.Term.T1(), pP), names(ds, ks, G, f, Ev.Term.inst(Ev.Term.inst(P0, Bk.Term.Rfl{}), a), pf))
    case Th.Typed.conv{+U0, p1, c}: names(ds, ks, G, t, U0, p1)
