import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../impl.bend as Th
import ./par.bend as P
import ./pars.bend as Ps
import ./meta_par.bend as MP

# Conversion
# ==========
#
# bend/bend2/bendtt.lean, S2: conv_sub, and conversion under each term form. The defs of the
# term forms are made by a script from a table of the forms.

# two terms that convert have substitutions that convert (Lean: conv_sub)
def conv_subst(+ds: List<&2, Bk.Def>, -a: Bk.Term, -b: Bk.Term, c: Th.Conv<ds, a, b>, +e: List<&2, Bk.Term>, +d: Nat) -> Th.Conv<ds, Ev.Term.subst(a, e, d), Ev.Term.subst(b, e, d)>:
  match c:
    case Th.Conv{+m, pa, pb}:
      Th.Conv{Ev.Term.subst(m, e, d), MP.pars_subst(ds, a, m, pa, e, d), MP.pars_subst(ds, b, m, pb, e, d)}

# two terms that convert have shifts that convert
def conv_shift(+ds: List<&2, Bk.Def>, -a: Bk.Term, -b: Bk.Term, c: Th.Conv<ds, a, b>, +d: Nat, +k: Nat) -> Th.Conv<ds, Ev.Term.shift(a, d, k), Ev.Term.shift(b, d, k)>:
  match c:
    case Th.Conv{+m, pa, pb}:
      Th.Conv{Ev.Term.shift(m, d, k), MP.pars_shift(ds, a, m, pa, d, k), MP.pars_shift(ds, b, m, pb, d, k)}

# Term forms
# ----------
#
# The parts of a form convert: the forms convert.


def conv_ann(-ds: List<&2, Bk.Def>, +x1: Bk.Term, +T1: Bk.Term, +x2: Bk.Term, +T2: Bk.Term, cx: Th.Conv<ds, x1, x2>, cT: Th.Conv<ds, T1, T2>) -> Th.Conv<ds, Bk.Term.Ann{x1, T1}, Bk.Term.Ann{x2, T2}>:
  match cx cT:
    case Th.Conv{+mx, lx, rx} Th.Conv{+mT, lT, rT}:
      Th.Conv{Bk.Term.Ann{mx, mT}, P.trans(ds, Bk.Term.Ann{x1, T1}, Bk.Term.Ann{mx, T1}, Bk.Term.Ann{mx, mT}, Ps.ann_x(ds, T1, x1, mx, lx, x1, {==}), Ps.ann_T(ds, mx, T1, mT, lT, T1, {==})), P.trans(ds, Bk.Term.Ann{x2, T2}, Bk.Term.Ann{mx, T2}, Bk.Term.Ann{mx, mT}, Ps.ann_x(ds, T2, x2, mx, rx, x2, {==}), Ps.ann_T(ds, mx, T2, mT, rT, T2, {==}))}

def conv_let(-ds: List<&2, Bk.Def>, +q: Bk.Quan, +v1: Bk.Term, +f1: Bk.Term, +v2: Bk.Term, +f2: Bk.Term, cv: Th.Conv<ds, v1, v2>, cf: Th.Conv<ds, f1, f2>) -> Th.Conv<ds, Bk.Term.Let{q, v1, f1}, Bk.Term.Let{q, v2, f2}>:
  match cv cf:
    case Th.Conv{+mv, lv, rv} Th.Conv{+mf, lf, rf}:
      Th.Conv{Bk.Term.Let{q, mv, mf}, P.trans(ds, Bk.Term.Let{q, v1, f1}, Bk.Term.Let{q, mv, f1}, Bk.Term.Let{q, mv, mf}, Ps.let_v(ds, q, f1, v1, mv, lv, v1, {==}), Ps.let_f(ds, q, mv, f1, mf, lf, f1, {==})), P.trans(ds, Bk.Term.Let{q, v2, f2}, Bk.Term.Let{q, mv, f2}, Bk.Term.Let{q, mv, mf}, Ps.let_v(ds, q, f2, v2, mv, rv, v2, {==}), Ps.let_f(ds, q, mv, f2, mf, rf, f2, {==}))}

def conv_typ(-ds: List<&2, Bk.Def>, +q1: Bk.Term, +q2: Bk.Term, cq: Th.Conv<ds, q1, q2>) -> Th.Conv<ds, Bk.Term.Typ{q1}, Bk.Term.Typ{q2}>:
  match cq:
    case Th.Conv{+mq, lq, rq}:
      Th.Conv{Bk.Term.Typ{mq}, Ps.typ_q(ds, q1, mq, lq, q1, {==}), Ps.typ_q(ds, q2, mq, rq, q2, {==})}

def conv_min(-ds: List<&2, Bk.Def>, +a1: Bk.Term, +b1: Bk.Term, +a2: Bk.Term, +b2: Bk.Term, ca: Th.Conv<ds, a1, a2>, cb: Th.Conv<ds, b1, b2>) -> Th.Conv<ds, Bk.Term.Min{a1, b1}, Bk.Term.Min{a2, b2}>:
  match ca cb:
    case Th.Conv{+ma, la, ra} Th.Conv{+mb, lb, rb}:
      Th.Conv{Bk.Term.Min{ma, mb}, P.trans(ds, Bk.Term.Min{a1, b1}, Bk.Term.Min{ma, b1}, Bk.Term.Min{ma, mb}, Ps.min_a(ds, b1, a1, ma, la, a1, {==}), Ps.min_b(ds, ma, b1, mb, lb, b1, {==})), P.trans(ds, Bk.Term.Min{a2, b2}, Bk.Term.Min{ma, b2}, Bk.Term.Min{ma, mb}, Ps.min_a(ds, b2, a2, ma, ra, a2, {==}), Ps.min_b(ds, ma, b2, mb, rb, b2, {==}))}

def conv_all(-ds: List<&2, Bk.Def>, +q: Bk.Quan, +A1: Bk.Term, +B1: Bk.Term, +A2: Bk.Term, +B2: Bk.Term, cA: Th.Conv<ds, A1, A2>, cB: Th.Conv<ds, B1, B2>) -> Th.Conv<ds, Bk.Term.All{q, A1, B1}, Bk.Term.All{q, A2, B2}>:
  match cA cB:
    case Th.Conv{+mA, lA, rA} Th.Conv{+mB, lB, rB}:
      Th.Conv{Bk.Term.All{q, mA, mB}, P.trans(ds, Bk.Term.All{q, A1, B1}, Bk.Term.All{q, mA, B1}, Bk.Term.All{q, mA, mB}, Ps.all_A(ds, q, B1, A1, mA, lA, A1, {==}), Ps.all_B(ds, q, mA, B1, mB, lB, B1, {==})), P.trans(ds, Bk.Term.All{q, A2, B2}, Bk.Term.All{q, mA, B2}, Bk.Term.All{q, mA, mB}, Ps.all_A(ds, q, B2, A2, mA, rA, A2, {==}), Ps.all_B(ds, q, mA, B2, mB, rB, B2, {==}))}

def conv_lam(-ds: List<&2, Bk.Def>, +q: Bk.Quan, +f1: Bk.Term, +f2: Bk.Term, cf: Th.Conv<ds, f1, f2>) -> Th.Conv<ds, Bk.Term.Lam{q, f1}, Bk.Term.Lam{q, f2}>:
  match cf:
    case Th.Conv{+mf, lf, rf}:
      Th.Conv{Bk.Term.Lam{q, mf}, Ps.lam_f(ds, q, f1, mf, lf, f1, {==}), Ps.lam_f(ds, q, f2, mf, rf, f2, {==})}

def conv_app(-ds: List<&2, Bk.Def>, +q: Bk.Quan, +f1: Bk.Term, +x1: Bk.Term, +f2: Bk.Term, +x2: Bk.Term, cf: Th.Conv<ds, f1, f2>, cx: Th.Conv<ds, x1, x2>) -> Th.Conv<ds, Bk.Term.App{q, f1, x1}, Bk.Term.App{q, f2, x2}>:
  match cf cx:
    case Th.Conv{+mf, lf, rf} Th.Conv{+mx, lx, rx}:
      Th.Conv{Bk.Term.App{q, mf, mx}, P.trans(ds, Bk.Term.App{q, f1, x1}, Bk.Term.App{q, mf, x1}, Bk.Term.App{q, mf, mx}, Ps.app_f(ds, q, x1, f1, mf, lf, f1, {==}), Ps.app_x(ds, q, mf, x1, mx, lx, x1, {==})), P.trans(ds, Bk.Term.App{q, f2, x2}, Bk.Term.App{q, mf, x2}, Bk.Term.App{q, mf, mx}, Ps.app_f(ds, q, x2, f2, mf, rf, f2, {==}), Ps.app_x(ds, q, mf, x2, mx, rx, x2, {==}))}

def conv_sig(-ds: List<&2, Bk.Def>, +q: Bk.Quan, +A1: Bk.Term, +B1: Bk.Term, +A2: Bk.Term, +B2: Bk.Term, cA: Th.Conv<ds, A1, A2>, cB: Th.Conv<ds, B1, B2>) -> Th.Conv<ds, Bk.Term.Sig{q, A1, B1}, Bk.Term.Sig{q, A2, B2}>:
  match cA cB:
    case Th.Conv{+mA, lA, rA} Th.Conv{+mB, lB, rB}:
      Th.Conv{Bk.Term.Sig{q, mA, mB}, P.trans(ds, Bk.Term.Sig{q, A1, B1}, Bk.Term.Sig{q, mA, B1}, Bk.Term.Sig{q, mA, mB}, Ps.sig_A(ds, q, B1, A1, mA, lA, A1, {==}), Ps.sig_B(ds, q, mA, B1, mB, lB, B1, {==})), P.trans(ds, Bk.Term.Sig{q, A2, B2}, Bk.Term.Sig{q, mA, B2}, Bk.Term.Sig{q, mA, mB}, Ps.sig_A(ds, q, B2, A2, mA, rA, A2, {==}), Ps.sig_B(ds, q, mA, B2, mB, rB, B2, {==}))}

def conv_tup(-ds: List<&2, Bk.Def>, +q: Bk.Quan, +a1: Bk.Term, +b1: Bk.Term, +a2: Bk.Term, +b2: Bk.Term, ca: Th.Conv<ds, a1, a2>, cb: Th.Conv<ds, b1, b2>) -> Th.Conv<ds, Bk.Term.Tup{q, a1, b1}, Bk.Term.Tup{q, a2, b2}>:
  match ca cb:
    case Th.Conv{+ma, la, ra} Th.Conv{+mb, lb, rb}:
      Th.Conv{Bk.Term.Tup{q, ma, mb}, P.trans(ds, Bk.Term.Tup{q, a1, b1}, Bk.Term.Tup{q, ma, b1}, Bk.Term.Tup{q, ma, mb}, Ps.tup_a(ds, q, b1, a1, ma, la, a1, {==}), Ps.tup_b(ds, q, ma, b1, mb, lb, b1, {==})), P.trans(ds, Bk.Term.Tup{q, a2, b2}, Bk.Term.Tup{q, ma, b2}, Bk.Term.Tup{q, ma, mb}, Ps.tup_a(ds, q, b2, a2, ma, ra, a2, {==}), Ps.tup_b(ds, q, ma, b2, mb, rb, b2, {==}))}

def conv_prj(-ds: List<&2, Bk.Def>, +h1: Bk.Term, +h2: Bk.Term, ch: Th.Conv<ds, h1, h2>) -> Th.Conv<ds, Bk.Term.Prj{h1}, Bk.Term.Prj{h2}>:
  match ch:
    case Th.Conv{+mh, lh, rh}:
      Th.Conv{Bk.Term.Prj{mh}, Ps.prj_h(ds, h1, mh, lh, h1, {==}), Ps.prj_h(ds, h2, mh, rh, h2, {==})}

def conv_mat(-ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +h1: Bk.Term, +m1: Bk.Term, +h2: Bk.Term, +m2: Bk.Term, ch: Th.Conv<ds, h1, h2>, cm: Th.Conv<ds, m1, m2>) -> Th.Conv<ds, Bk.Term.Mat{k, h1, m1}, Bk.Term.Mat{k, h2, m2}>:
  match ch cm:
    case Th.Conv{+mh, lh, rh} Th.Conv{+mm, lm, rm}:
      Th.Conv{Bk.Term.Mat{k, mh, mm}, P.trans(ds, Bk.Term.Mat{k, h1, m1}, Bk.Term.Mat{k, mh, m1}, Bk.Term.Mat{k, mh, mm}, Ps.mat_h(ds, k, m1, h1, mh, lh, h1, {==}), Ps.mat_m(ds, k, mh, m1, mm, lm, m1, {==})), P.trans(ds, Bk.Term.Mat{k, h2, m2}, Bk.Term.Mat{k, mh, m2}, Bk.Term.Mat{k, mh, mm}, Ps.mat_h(ds, k, m2, h2, mh, rh, h2, {==}), Ps.mat_m(ds, k, mh, m2, mm, rm, m2, {==}))}

def conv_eql(-ds: List<&2, Bk.Def>, +a1: Bk.Term, +b1: Bk.Term, +T1: Bk.Term, +a2: Bk.Term, +b2: Bk.Term, +T2: Bk.Term, ca: Th.Conv<ds, a1, a2>, cb: Th.Conv<ds, b1, b2>, cT: Th.Conv<ds, T1, T2>) -> Th.Conv<ds, Bk.Term.Eql{a1, b1, T1}, Bk.Term.Eql{a2, b2, T2}>:
  match ca cb cT:
    case Th.Conv{+ma, la, ra} Th.Conv{+mb, lb, rb} Th.Conv{+mT, lT, rT}:
      Th.Conv{Bk.Term.Eql{ma, mb, mT}, P.trans(ds, Bk.Term.Eql{a1, b1, T1}, Bk.Term.Eql{ma, mb, T1}, Bk.Term.Eql{ma, mb, mT}, P.trans(ds, Bk.Term.Eql{a1, b1, T1}, Bk.Term.Eql{ma, b1, T1}, Bk.Term.Eql{ma, mb, T1}, Ps.eql_a(ds, b1, T1, a1, ma, la, a1, {==}), Ps.eql_b(ds, ma, T1, b1, mb, lb, b1, {==})), Ps.eql_T(ds, ma, mb, T1, mT, lT, T1, {==})), P.trans(ds, Bk.Term.Eql{a2, b2, T2}, Bk.Term.Eql{ma, mb, T2}, Bk.Term.Eql{ma, mb, mT}, P.trans(ds, Bk.Term.Eql{a2, b2, T2}, Bk.Term.Eql{ma, b2, T2}, Bk.Term.Eql{ma, mb, T2}, Ps.eql_a(ds, b2, T2, a2, ma, ra, a2, {==}), Ps.eql_b(ds, ma, T2, b2, mb, rb, b2, {==})), Ps.eql_T(ds, ma, mb, T2, mT, rT, T2, {==}))}

def conv_rwt(-ds: List<&2, Bk.Def>, +e1: Bk.Term, +P1: Bk.Term, +f1: Bk.Term, +e2: Bk.Term, +P2: Bk.Term, +f2: Bk.Term, ce: Th.Conv<ds, e1, e2>, cP: Th.Conv<ds, P1, P2>, cf: Th.Conv<ds, f1, f2>) -> Th.Conv<ds, Bk.Term.Rwt{e1, P1, f1}, Bk.Term.Rwt{e2, P2, f2}>:
  match ce cP cf:
    case Th.Conv{+me, le, re} Th.Conv{+mP, lP, rP} Th.Conv{+mf, lf, rf}:
      Th.Conv{Bk.Term.Rwt{me, mP, mf}, P.trans(ds, Bk.Term.Rwt{e1, P1, f1}, Bk.Term.Rwt{me, mP, f1}, Bk.Term.Rwt{me, mP, mf}, P.trans(ds, Bk.Term.Rwt{e1, P1, f1}, Bk.Term.Rwt{me, P1, f1}, Bk.Term.Rwt{me, mP, f1}, Ps.rwt_e(ds, P1, f1, e1, me, le, e1, {==}), Ps.rwt_P(ds, me, f1, P1, mP, lP, P1, {==})), Ps.rwt_f(ds, me, mP, f1, mf, lf, f1, {==})), P.trans(ds, Bk.Term.Rwt{e2, P2, f2}, Bk.Term.Rwt{me, mP, f2}, Bk.Term.Rwt{me, mP, mf}, P.trans(ds, Bk.Term.Rwt{e2, P2, f2}, Bk.Term.Rwt{me, P2, f2}, Bk.Term.Rwt{me, mP, f2}, Ps.rwt_e(ds, P2, f2, e2, me, re, e2, {==}), Ps.rwt_P(ds, me, f2, P2, mP, rP, P2, {==})), Ps.rwt_f(ds, me, mP, f2, mf, rf, f2, {==}))}
