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
import ./part_book.bend as Pb
import ./par.bend as P
import ./pars.bend as Ps
import ./weak_rel.bend as W
import ./weak_hide.bend as Hi
import ./weak_view.bend as V
import ./weak_flip.bend as Fl

# A step in the part is some steps in the book
# ============================================
#
# back: when U relates t and w, a step of w in the part is some steps of t in the book, and U holds after
# them. The cases are made by a script from the rules of MP.Step.

def back.ann.j(+ds: W.Defs(), +ks: W.Names(), -t: Bk.Term, -w2: Bk.Term, +x: Bk.Term, +x2: Bk.Term, +T: Bk.Term, +T2: Bk.Term, +c1: Bk.Term, +c2: Bk.Term, +eu: {w2 == Bk.Term.Ann{x2, T2} : Bk.Term}, p_: Th.Pars<ds, t, Bk.Term.Ann{c1, c2}>, j0: Fl.Behind<ds, ks, c1, x2>, j1: Fl.Behind<ds, ks, c2, T2>) -> Fl.Behind<ds, ks, t, w2>:
  match j0 j1:
    case Fl.Behind{+c12, p0, r0} Fl.Behind{+c22, p1, r1}:
      Fl.Behind{Bk.Term.Ann{c12, c22}, P.trans(ds, t, Bk.Term.Ann{c1, c2}, Bk.Term.Ann{c12, c22}, p_, P.trans(ds, Bk.Term.Ann{c1, c2}, Bk.Term.Ann{c12, c2}, Bk.Term.Ann{c12, c22}, Ps.ann_x(ds, c2, c1, c12, p0, c1, {==}), Ps.ann_T(ds, c12, c2, c22, p1, c2, {==}))), W.U.ann{c12, x2, c22, T2, r0, r1, {==}, eu}}

def back.ann(+ds: W.Defs(), +ks: W.Names(), -t: Bk.Term, -w2: Bk.Term, +x: Bk.Term, +x2: Bk.Term, +T: Bk.Term, +T2: Bk.Term, +eu: {w2 == Bk.Term.Ann{x2, T2} : Bk.Term}, vw: Fl.F2<ds, (y => W.U<ds, ks, 0n, y, x>), (z => W.U<ds, ks, 0n, z, T>), (y => z => Bk.Term.Ann{y, z}), t>, i0: (@y: Bk.Term -> @z: W.U<ds, ks, 0n, y, x> -> Fl.Behind<ds, ks, y, x2>), i1: (@y: Bk.Term -> @z: W.U<ds, ks, 0n, y, T> -> Fl.Behind<ds, ks, y, T2>)) -> Fl.Behind<ds, ks, t, w2>:
  match vw:
    case Fl.F2{+c1, +c2, p_, q0, q1}:
      back.ann.j(ds, ks, t, w2, x, x2, T, T2, c1, c2, eu, p_, i0(c1, q0), i1(c2, q1))

def back.lett.j(+ds: W.Defs(), +ks: W.Names(), -t: Bk.Term, -w2: Bk.Term, +q: Bk.Quan, +v: Bk.Term, +v2: Bk.Term, +f: Bk.Term, +f2: Bk.Term, +c1: Bk.Term, +c2: Bk.Term, +eu: {w2 == Bk.Term.Let{q, v2, f2} : Bk.Term}, p_: Th.Pars<ds, t, Bk.Term.Let{q, c1, c2}>, j0: Fl.Behind<ds, ks, c1, v2>, j1: Fl.Behind<ds, ks, c2, f2>) -> Fl.Behind<ds, ks, t, w2>:
  match j0 j1:
    case Fl.Behind{+c12, p0, r0} Fl.Behind{+c22, p1, r1}:
      Fl.Behind{Bk.Term.Let{q, c12, c22}, P.trans(ds, t, Bk.Term.Let{q, c1, c2}, Bk.Term.Let{q, c12, c22}, p_, P.trans(ds, Bk.Term.Let{q, c1, c2}, Bk.Term.Let{q, c12, c2}, Bk.Term.Let{q, c12, c22}, Ps.let_v(ds, q, c2, c1, c12, p0, c1, {==}), Ps.let_f(ds, q, c12, c2, c22, p1, c2, {==}))), W.U.lett{q, c12, v2, c22, f2, r0, r1, {==}, eu}}

def back.lett(+ds: W.Defs(), +ks: W.Names(), -t: Bk.Term, -w2: Bk.Term, +q: Bk.Quan, +v: Bk.Term, +v2: Bk.Term, +f: Bk.Term, +f2: Bk.Term, +eu: {w2 == Bk.Term.Let{q, v2, f2} : Bk.Term}, vw: Fl.F2<ds, (y => W.U<ds, ks, 0n, y, v>), (z => W.U<ds, ks, 0n, z, f>), (y => z => Bk.Term.Let{q, y, z}), t>, i0: (@y: Bk.Term -> @z: W.U<ds, ks, 0n, y, v> -> Fl.Behind<ds, ks, y, v2>), i1: (@y: Bk.Term -> @z: W.U<ds, ks, 0n, y, f> -> Fl.Behind<ds, ks, y, f2>)) -> Fl.Behind<ds, ks, t, w2>:
  match vw:
    case Fl.F2{+c1, +c2, p_, q0, q1}:
      back.lett.j(ds, ks, t, w2, q, v, v2, f, f2, c1, c2, eu, p_, i0(c1, q0), i1(c2, q1))

def back.typ.j(+ds: W.Defs(), +ks: W.Names(), -t: Bk.Term, -w2: Bk.Term, +g: Bk.Term, +g2: Bk.Term, +c1: Bk.Term, +eu: {w2 == Bk.Term.Typ{g2} : Bk.Term}, p_: Th.Pars<ds, t, Bk.Term.Typ{c1}>, j0: Fl.Behind<ds, ks, c1, g2>) -> Fl.Behind<ds, ks, t, w2>:
  match j0:
    case Fl.Behind{+c12, p0, r0}:
      Fl.Behind{Bk.Term.Typ{c12}, P.trans(ds, t, Bk.Term.Typ{c1}, Bk.Term.Typ{c12}, p_, Ps.typ_q(ds, c1, c12, p0, c1, {==})), W.U.typ{c12, g2, r0, {==}, eu}}

def back.typ(+ds: W.Defs(), +ks: W.Names(), -t: Bk.Term, -w2: Bk.Term, +g: Bk.Term, +g2: Bk.Term, +eu: {w2 == Bk.Term.Typ{g2} : Bk.Term}, vw: Fl.F1<ds, (y => W.U<ds, ks, 0n, y, g>), (y => Bk.Term.Typ{y}), t>, i0: (@y: Bk.Term -> @z: W.U<ds, ks, 0n, y, g> -> Fl.Behind<ds, ks, y, g2>)) -> Fl.Behind<ds, ks, t, w2>:
  match vw:
    case Fl.F1{+c1, p_, q0}:
      back.typ.j(ds, ks, t, w2, g, g2, c1, eu, p_, i0(c1, q0))

def back.min.j(+ds: W.Defs(), +ks: W.Names(), -t: Bk.Term, -w2: Bk.Term, +a: Bk.Term, +a2: Bk.Term, +b: Bk.Term, +b2: Bk.Term, +c1: Bk.Term, +c2: Bk.Term, +eu: {w2 == Bk.Term.Min{a2, b2} : Bk.Term}, p_: Th.Pars<ds, t, Bk.Term.Min{c1, c2}>, j0: Fl.Behind<ds, ks, c1, a2>, j1: Fl.Behind<ds, ks, c2, b2>) -> Fl.Behind<ds, ks, t, w2>:
  match j0 j1:
    case Fl.Behind{+c12, p0, r0} Fl.Behind{+c22, p1, r1}:
      Fl.Behind{Bk.Term.Min{c12, c22}, P.trans(ds, t, Bk.Term.Min{c1, c2}, Bk.Term.Min{c12, c22}, p_, P.trans(ds, Bk.Term.Min{c1, c2}, Bk.Term.Min{c12, c2}, Bk.Term.Min{c12, c22}, Ps.min_a(ds, c2, c1, c12, p0, c1, {==}), Ps.min_b(ds, c12, c2, c22, p1, c2, {==}))), W.U.min{c12, a2, c22, b2, r0, r1, {==}, eu}}

def back.min(+ds: W.Defs(), +ks: W.Names(), -t: Bk.Term, -w2: Bk.Term, +a: Bk.Term, +a2: Bk.Term, +b: Bk.Term, +b2: Bk.Term, +eu: {w2 == Bk.Term.Min{a2, b2} : Bk.Term}, vw: Fl.F2<ds, (y => W.U<ds, ks, 0n, y, a>), (z => W.U<ds, ks, 0n, z, b>), (y => z => Bk.Term.Min{y, z}), t>, i0: (@y: Bk.Term -> @z: W.U<ds, ks, 0n, y, a> -> Fl.Behind<ds, ks, y, a2>), i1: (@y: Bk.Term -> @z: W.U<ds, ks, 0n, y, b> -> Fl.Behind<ds, ks, y, b2>)) -> Fl.Behind<ds, ks, t, w2>:
  match vw:
    case Fl.F2{+c1, +c2, p_, q0, q1}:
      back.min.j(ds, ks, t, w2, a, a2, b, b2, c1, c2, eu, p_, i0(c1, q0), i1(c2, q1))

def back.all.j(+ds: W.Defs(), +ks: W.Names(), -t: Bk.Term, -w2: Bk.Term, +q: Bk.Quan, +A: Bk.Term, +A2: Bk.Term, +B: Bk.Term, +B2: Bk.Term, +c1: Bk.Term, +c2: Bk.Term, +eu: {w2 == Bk.Term.All{q, A2, B2} : Bk.Term}, p_: Th.Pars<ds, t, Bk.Term.All{q, c1, c2}>, j0: Fl.Behind<ds, ks, c1, A2>, j1: Fl.Behind<ds, ks, c2, B2>) -> Fl.Behind<ds, ks, t, w2>:
  match j0 j1:
    case Fl.Behind{+c12, p0, r0} Fl.Behind{+c22, p1, r1}:
      Fl.Behind{Bk.Term.All{q, c12, c22}, P.trans(ds, t, Bk.Term.All{q, c1, c2}, Bk.Term.All{q, c12, c22}, p_, P.trans(ds, Bk.Term.All{q, c1, c2}, Bk.Term.All{q, c12, c2}, Bk.Term.All{q, c12, c22}, Ps.all_A(ds, q, c2, c1, c12, p0, c1, {==}), Ps.all_B(ds, q, c12, c2, c22, p1, c2, {==}))), W.U.all{q, c12, A2, c22, B2, r0, r1, {==}, eu}}

def back.all(+ds: W.Defs(), +ks: W.Names(), -t: Bk.Term, -w2: Bk.Term, +q: Bk.Quan, +A: Bk.Term, +A2: Bk.Term, +B: Bk.Term, +B2: Bk.Term, +eu: {w2 == Bk.Term.All{q, A2, B2} : Bk.Term}, vw: Fl.F2<ds, (y => W.U<ds, ks, 0n, y, A>), (z => W.U<ds, ks, 0n, z, B>), (y => z => Bk.Term.All{q, y, z}), t>, i0: (@y: Bk.Term -> @z: W.U<ds, ks, 0n, y, A> -> Fl.Behind<ds, ks, y, A2>), i1: (@y: Bk.Term -> @z: W.U<ds, ks, 0n, y, B> -> Fl.Behind<ds, ks, y, B2>)) -> Fl.Behind<ds, ks, t, w2>:
  match vw:
    case Fl.F2{+c1, +c2, p_, q0, q1}:
      back.all.j(ds, ks, t, w2, q, A, A2, B, B2, c1, c2, eu, p_, i0(c1, q0), i1(c2, q1))

def back.lam.j(+ds: W.Defs(), +ks: W.Names(), -t: Bk.Term, -w2: Bk.Term, +q: Bk.Quan, +p: Bk.Quan, +ep: {Th.Quan.lams_as(p, q) == True{} : Bool}, +f: Bk.Term, +f2: Bk.Term, +c1: Bk.Term, +eu: {w2 == Bk.Term.Lam{p, f2} : Bk.Term}, p_: Th.Pars<ds, t, Bk.Term.Lam{q, c1}>, j0: Fl.Behind<ds, ks, c1, f2>) -> Fl.Behind<ds, ks, t, w2>:
  match j0:
    case Fl.Behind{+c12, p0, r0}:
      Fl.Behind{Bk.Term.Lam{p, c12}, P.trans(ds, t, Bk.Term.Lam{q, c1}, Bk.Term.Lam{p, c12}, p_, P.trans(ds, Bk.Term.Lam{q, c1}, Bk.Term.Lam{q, c12}, Bk.Term.Lam{p, c12}, Ps.lam_f(ds, q, c1, c12, p0, c1, {==}), P.one(ds, Bk.Term.Lam{q, c12}, Bk.Term.Lam{p, c12}, Th.Par.lam{q, p, c12, c12, P.refl(ds, c12), ep, {==}, {==}}))), W.U.lam{p, c12, f2, r0, {==}, eu}}

def back.lam(+ds: W.Defs(), +ks: W.Names(), -t: Bk.Term, -w2: Bk.Term, +q: Bk.Quan, +p: Bk.Quan, +ep: {Th.Quan.lams_as(p, q) == True{} : Bool}, +f: Bk.Term, +f2: Bk.Term, +eu: {w2 == Bk.Term.Lam{p, f2} : Bk.Term}, vw: Fl.F1<ds, (y => W.U<ds, ks, 0n, y, f>), (y => Bk.Term.Lam{q, y}), t>, i0: (@y: Bk.Term -> @z: W.U<ds, ks, 0n, y, f> -> Fl.Behind<ds, ks, y, f2>)) -> Fl.Behind<ds, ks, t, w2>:
  match vw:
    case Fl.F1{+c1, p_, q0}:
      back.lam.j(ds, ks, t, w2, q, p, ep, f, f2, c1, eu, p_, i0(c1, q0))

def back.app.j(+ds: W.Defs(), +ks: W.Names(), -t: Bk.Term, -w2: Bk.Term, +q: Bk.Quan, +f: Bk.Term, +f2: Bk.Term, +x: Bk.Term, +x2: Bk.Term, +c1: Bk.Term, +c2: Bk.Term, +eu: {w2 == Bk.Term.App{q, f2, x2} : Bk.Term}, p_: Th.Pars<ds, t, Bk.Term.App{q, c1, c2}>, j0: Fl.Behind<ds, ks, c1, f2>, j1: Fl.Behind<ds, ks, c2, x2>) -> Fl.Behind<ds, ks, t, w2>:
  match j0 j1:
    case Fl.Behind{+c12, p0, r0} Fl.Behind{+c22, p1, r1}:
      Fl.Behind{Bk.Term.App{q, c12, c22}, P.trans(ds, t, Bk.Term.App{q, c1, c2}, Bk.Term.App{q, c12, c22}, p_, P.trans(ds, Bk.Term.App{q, c1, c2}, Bk.Term.App{q, c12, c2}, Bk.Term.App{q, c12, c22}, Ps.app_f(ds, q, c2, c1, c12, p0, c1, {==}), Ps.app_x(ds, q, c12, c2, c22, p1, c2, {==}))), W.U.app{q, c12, f2, c22, x2, r0, r1, {==}, eu}}

def back.app(+ds: W.Defs(), +ks: W.Names(), -t: Bk.Term, -w2: Bk.Term, +q: Bk.Quan, +f: Bk.Term, +f2: Bk.Term, +x: Bk.Term, +x2: Bk.Term, +eu: {w2 == Bk.Term.App{q, f2, x2} : Bk.Term}, vw: Fl.F2<ds, (y => W.U<ds, ks, 0n, y, f>), (z => W.U<ds, ks, 0n, z, x>), (y => z => Bk.Term.App{q, y, z}), t>, i0: (@y: Bk.Term -> @z: W.U<ds, ks, 0n, y, f> -> Fl.Behind<ds, ks, y, f2>), i1: (@y: Bk.Term -> @z: W.U<ds, ks, 0n, y, x> -> Fl.Behind<ds, ks, y, x2>)) -> Fl.Behind<ds, ks, t, w2>:
  match vw:
    case Fl.F2{+c1, +c2, p_, q0, q1}:
      back.app.j(ds, ks, t, w2, q, f, f2, x, x2, c1, c2, eu, p_, i0(c1, q0), i1(c2, q1))

def back.sig.j(+ds: W.Defs(), +ks: W.Names(), -t: Bk.Term, -w2: Bk.Term, +q: Bk.Quan, +A: Bk.Term, +A2: Bk.Term, +B: Bk.Term, +B2: Bk.Term, +c1: Bk.Term, +c2: Bk.Term, +eu: {w2 == Bk.Term.Sig{q, A2, B2} : Bk.Term}, p_: Th.Pars<ds, t, Bk.Term.Sig{q, c1, c2}>, j0: Fl.Behind<ds, ks, c1, A2>, j1: Fl.Behind<ds, ks, c2, B2>) -> Fl.Behind<ds, ks, t, w2>:
  match j0 j1:
    case Fl.Behind{+c12, p0, r0} Fl.Behind{+c22, p1, r1}:
      Fl.Behind{Bk.Term.Sig{q, c12, c22}, P.trans(ds, t, Bk.Term.Sig{q, c1, c2}, Bk.Term.Sig{q, c12, c22}, p_, P.trans(ds, Bk.Term.Sig{q, c1, c2}, Bk.Term.Sig{q, c12, c2}, Bk.Term.Sig{q, c12, c22}, Ps.sig_A(ds, q, c2, c1, c12, p0, c1, {==}), Ps.sig_B(ds, q, c12, c2, c22, p1, c2, {==}))), W.U.sig{q, c12, A2, c22, B2, r0, r1, {==}, eu}}

def back.sig(+ds: W.Defs(), +ks: W.Names(), -t: Bk.Term, -w2: Bk.Term, +q: Bk.Quan, +A: Bk.Term, +A2: Bk.Term, +B: Bk.Term, +B2: Bk.Term, +eu: {w2 == Bk.Term.Sig{q, A2, B2} : Bk.Term}, vw: Fl.F2<ds, (y => W.U<ds, ks, 0n, y, A>), (z => W.U<ds, ks, 0n, z, B>), (y => z => Bk.Term.Sig{q, y, z}), t>, i0: (@y: Bk.Term -> @z: W.U<ds, ks, 0n, y, A> -> Fl.Behind<ds, ks, y, A2>), i1: (@y: Bk.Term -> @z: W.U<ds, ks, 0n, y, B> -> Fl.Behind<ds, ks, y, B2>)) -> Fl.Behind<ds, ks, t, w2>:
  match vw:
    case Fl.F2{+c1, +c2, p_, q0, q1}:
      back.sig.j(ds, ks, t, w2, q, A, A2, B, B2, c1, c2, eu, p_, i0(c1, q0), i1(c2, q1))

def back.tup.j(+ds: W.Defs(), +ks: W.Names(), -t: Bk.Term, -w2: Bk.Term, +q: Bk.Quan, +a: Bk.Term, +a2: Bk.Term, +b: Bk.Term, +b2: Bk.Term, +c1: Bk.Term, +c2: Bk.Term, +eu: {w2 == Bk.Term.Tup{q, a2, b2} : Bk.Term}, p_: Th.Pars<ds, t, Bk.Term.Tup{q, c1, c2}>, j0: Fl.Behind<ds, ks, c1, a2>, j1: Fl.Behind<ds, ks, c2, b2>) -> Fl.Behind<ds, ks, t, w2>:
  match j0 j1:
    case Fl.Behind{+c12, p0, r0} Fl.Behind{+c22, p1, r1}:
      Fl.Behind{Bk.Term.Tup{q, c12, c22}, P.trans(ds, t, Bk.Term.Tup{q, c1, c2}, Bk.Term.Tup{q, c12, c22}, p_, P.trans(ds, Bk.Term.Tup{q, c1, c2}, Bk.Term.Tup{q, c12, c2}, Bk.Term.Tup{q, c12, c22}, Ps.tup_a(ds, q, c2, c1, c12, p0, c1, {==}), Ps.tup_b(ds, q, c12, c2, c22, p1, c2, {==}))), W.U.tup{q, c12, a2, c22, b2, r0, r1, {==}, eu}}

def back.tup(+ds: W.Defs(), +ks: W.Names(), -t: Bk.Term, -w2: Bk.Term, +q: Bk.Quan, +a: Bk.Term, +a2: Bk.Term, +b: Bk.Term, +b2: Bk.Term, +eu: {w2 == Bk.Term.Tup{q, a2, b2} : Bk.Term}, vw: Fl.F2<ds, (y => W.U<ds, ks, 0n, y, a>), (z => W.U<ds, ks, 0n, z, b>), (y => z => Bk.Term.Tup{q, y, z}), t>, i0: (@y: Bk.Term -> @z: W.U<ds, ks, 0n, y, a> -> Fl.Behind<ds, ks, y, a2>), i1: (@y: Bk.Term -> @z: W.U<ds, ks, 0n, y, b> -> Fl.Behind<ds, ks, y, b2>)) -> Fl.Behind<ds, ks, t, w2>:
  match vw:
    case Fl.F2{+c1, +c2, p_, q0, q1}:
      back.tup.j(ds, ks, t, w2, q, a, a2, b, b2, c1, c2, eu, p_, i0(c1, q0), i1(c2, q1))

def back.prj.j(+ds: W.Defs(), +ks: W.Names(), -t: Bk.Term, -w2: Bk.Term, +h: Bk.Term, +h2: Bk.Term, +c1: Bk.Term, +eu: {w2 == Bk.Term.Prj{h2} : Bk.Term}, p_: Th.Pars<ds, t, Bk.Term.Prj{c1}>, j0: Fl.Behind<ds, ks, c1, h2>) -> Fl.Behind<ds, ks, t, w2>:
  match j0:
    case Fl.Behind{+c12, p0, r0}:
      Fl.Behind{Bk.Term.Prj{c12}, P.trans(ds, t, Bk.Term.Prj{c1}, Bk.Term.Prj{c12}, p_, Ps.prj_h(ds, c1, c12, p0, c1, {==})), W.U.prj{c12, h2, r0, {==}, eu}}

def back.prj(+ds: W.Defs(), +ks: W.Names(), -t: Bk.Term, -w2: Bk.Term, +h: Bk.Term, +h2: Bk.Term, +eu: {w2 == Bk.Term.Prj{h2} : Bk.Term}, vw: Fl.F1<ds, (y => W.U<ds, ks, 0n, y, h>), (y => Bk.Term.Prj{y}), t>, i0: (@y: Bk.Term -> @z: W.U<ds, ks, 0n, y, h> -> Fl.Behind<ds, ks, y, h2>)) -> Fl.Behind<ds, ks, t, w2>:
  match vw:
    case Fl.F1{+c1, p_, q0}:
      back.prj.j(ds, ks, t, w2, h, h2, c1, eu, p_, i0(c1, q0))

def back.mat.j(+ds: W.Defs(), +ks: W.Names(), -t: Bk.Term, -w2: Bk.Term, +k: W.Name(), +h: Bk.Term, +h2: Bk.Term, +m: Bk.Term, +m2: Bk.Term, +c1: Bk.Term, +c2: Bk.Term, +eu: {w2 == Bk.Term.Mat{k, h2, m2} : Bk.Term}, p_: Th.Pars<ds, t, Bk.Term.Mat{k, c1, c2}>, j0: Fl.Behind<ds, ks, c1, h2>, j1: Fl.Behind<ds, ks, c2, m2>) -> Fl.Behind<ds, ks, t, w2>:
  match j0 j1:
    case Fl.Behind{+c12, p0, r0} Fl.Behind{+c22, p1, r1}:
      Fl.Behind{Bk.Term.Mat{k, c12, c22}, P.trans(ds, t, Bk.Term.Mat{k, c1, c2}, Bk.Term.Mat{k, c12, c22}, p_, P.trans(ds, Bk.Term.Mat{k, c1, c2}, Bk.Term.Mat{k, c12, c2}, Bk.Term.Mat{k, c12, c22}, Ps.mat_h(ds, k, c2, c1, c12, p0, c1, {==}), Ps.mat_m(ds, k, c12, c2, c22, p1, c2, {==}))), W.U.mat{k, c12, h2, c22, m2, r0, r1, {==}, eu}}

def back.mat(+ds: W.Defs(), +ks: W.Names(), -t: Bk.Term, -w2: Bk.Term, +k: W.Name(), +h: Bk.Term, +h2: Bk.Term, +m: Bk.Term, +m2: Bk.Term, +eu: {w2 == Bk.Term.Mat{k, h2, m2} : Bk.Term}, vw: Fl.F2<ds, (y => W.U<ds, ks, 0n, y, h>), (z => W.U<ds, ks, 0n, z, m>), (y => z => Bk.Term.Mat{k, y, z}), t>, i0: (@y: Bk.Term -> @z: W.U<ds, ks, 0n, y, h> -> Fl.Behind<ds, ks, y, h2>), i1: (@y: Bk.Term -> @z: W.U<ds, ks, 0n, y, m> -> Fl.Behind<ds, ks, y, m2>)) -> Fl.Behind<ds, ks, t, w2>:
  match vw:
    case Fl.F2{+c1, +c2, p_, q0, q1}:
      back.mat.j(ds, ks, t, w2, k, h, h2, m, m2, c1, c2, eu, p_, i0(c1, q0), i1(c2, q1))

def back.eql.j(+ds: W.Defs(), +ks: W.Names(), -t: Bk.Term, -w2: Bk.Term, +a: Bk.Term, +a2: Bk.Term, +b: Bk.Term, +b2: Bk.Term, +T: Bk.Term, +T2: Bk.Term, +c1: Bk.Term, +c2: Bk.Term, +c3: Bk.Term, +eu: {w2 == Bk.Term.Eql{a2, b2, T2} : Bk.Term}, p_: Th.Pars<ds, t, Bk.Term.Eql{c1, c2, c3}>, j0: Fl.Behind<ds, ks, c1, a2>, j1: Fl.Behind<ds, ks, c2, b2>, j2: Fl.Behind<ds, ks, c3, T2>) -> Fl.Behind<ds, ks, t, w2>:
  match j0 j1 j2:
    case Fl.Behind{+c12, p0, r0} Fl.Behind{+c22, p1, r1} Fl.Behind{+c32, p2, r2}:
      Fl.Behind{Bk.Term.Eql{c12, c22, c32}, P.trans(ds, t, Bk.Term.Eql{c1, c2, c3}, Bk.Term.Eql{c12, c22, c32}, p_, P.trans(ds, Bk.Term.Eql{c1, c2, c3}, Bk.Term.Eql{c12, c2, c3}, Bk.Term.Eql{c12, c22, c32}, Ps.eql_a(ds, c2, c3, c1, c12, p0, c1, {==}), P.trans(ds, Bk.Term.Eql{c12, c2, c3}, Bk.Term.Eql{c12, c22, c3}, Bk.Term.Eql{c12, c22, c32}, Ps.eql_b(ds, c12, c3, c2, c22, p1, c2, {==}), Ps.eql_T(ds, c12, c22, c3, c32, p2, c3, {==})))), W.U.eql{c12, a2, c22, b2, c32, T2, r0, r1, r2, {==}, eu}}

def back.eql(+ds: W.Defs(), +ks: W.Names(), -t: Bk.Term, -w2: Bk.Term, +a: Bk.Term, +a2: Bk.Term, +b: Bk.Term, +b2: Bk.Term, +T: Bk.Term, +T2: Bk.Term, +eu: {w2 == Bk.Term.Eql{a2, b2, T2} : Bk.Term}, vw: Fl.F3<ds, (y => W.U<ds, ks, 0n, y, a>), (z => W.U<ds, ks, 0n, z, b>), (o => W.U<ds, ks, 0n, o, T>), (y => z => o => Bk.Term.Eql{y, z, o}), t>, i0: (@y: Bk.Term -> @z: W.U<ds, ks, 0n, y, a> -> Fl.Behind<ds, ks, y, a2>), i1: (@y: Bk.Term -> @z: W.U<ds, ks, 0n, y, b> -> Fl.Behind<ds, ks, y, b2>), i2: (@y: Bk.Term -> @z: W.U<ds, ks, 0n, y, T> -> Fl.Behind<ds, ks, y, T2>)) -> Fl.Behind<ds, ks, t, w2>:
  match vw:
    case Fl.F3{+c1, +c2, +c3, p_, q0, q1, q2}:
      back.eql.j(ds, ks, t, w2, a, a2, b, b2, T, T2, c1, c2, c3, eu, p_, i0(c1, q0), i1(c2, q1), i2(c3, q2))

def back.rwt.j(+ds: W.Defs(), +ks: W.Names(), -t: Bk.Term, -w2: Bk.Term, +e: Bk.Term, +e2: Bk.Term, +P: Bk.Term, +P2: Bk.Term, +f: Bk.Term, +f2: Bk.Term, +c1: Bk.Term, +c2: Bk.Term, +c3: Bk.Term, +eu: {w2 == Bk.Term.Rwt{e2, P2, f2} : Bk.Term}, p_: Th.Pars<ds, t, Bk.Term.Rwt{c1, c2, c3}>, j0: Fl.Behind<ds, ks, c1, e2>, j1: Fl.Behind<ds, ks, c2, P2>, j2: Fl.Behind<ds, ks, c3, f2>) -> Fl.Behind<ds, ks, t, w2>:
  match j0 j1 j2:
    case Fl.Behind{+c12, p0, r0} Fl.Behind{+c22, p1, r1} Fl.Behind{+c32, p2, r2}:
      Fl.Behind{Bk.Term.Rwt{c12, c22, c32}, P.trans(ds, t, Bk.Term.Rwt{c1, c2, c3}, Bk.Term.Rwt{c12, c22, c32}, p_, P.trans(ds, Bk.Term.Rwt{c1, c2, c3}, Bk.Term.Rwt{c12, c2, c3}, Bk.Term.Rwt{c12, c22, c32}, Ps.rwt_e(ds, c2, c3, c1, c12, p0, c1, {==}), P.trans(ds, Bk.Term.Rwt{c12, c2, c3}, Bk.Term.Rwt{c12, c22, c3}, Bk.Term.Rwt{c12, c22, c32}, Ps.rwt_P(ds, c12, c3, c2, c22, p1, c2, {==}), Ps.rwt_f(ds, c12, c22, c3, c32, p2, c3, {==})))), W.U.rwt{c12, e2, c22, P2, c32, f2, r0, r1, r2, {==}, eu}}

def back.rwt(+ds: W.Defs(), +ks: W.Names(), -t: Bk.Term, -w2: Bk.Term, +e: Bk.Term, +e2: Bk.Term, +P: Bk.Term, +P2: Bk.Term, +f: Bk.Term, +f2: Bk.Term, +eu: {w2 == Bk.Term.Rwt{e2, P2, f2} : Bk.Term}, vw: Fl.F3<ds, (y => W.U<ds, ks, 0n, y, e>), (z => W.U<ds, ks, 0n, z, P>), (o => W.U<ds, ks, 0n, o, f>), (y => z => o => Bk.Term.Rwt{y, z, o}), t>, i0: (@y: Bk.Term -> @z: W.U<ds, ks, 0n, y, e> -> Fl.Behind<ds, ks, y, e2>), i1: (@y: Bk.Term -> @z: W.U<ds, ks, 0n, y, P> -> Fl.Behind<ds, ks, y, P2>), i2: (@y: Bk.Term -> @z: W.U<ds, ks, 0n, y, f> -> Fl.Behind<ds, ks, y, f2>)) -> Fl.Behind<ds, ks, t, w2>:
  match vw:
    case Fl.F3{+c1, +c2, +c3, p_, q0, q1, q2}:
      back.rwt.j(ds, ks, t, w2, e, e2, P, P2, f, f2, c1, c2, c3, eu, p_, i0(c1, q0), i1(c2, q1), i2(c3, q2))

def back.unlet.j(+ds: W.Defs(), +ks: W.Names(), -t: Bk.Term, -w2: Bk.Term, +q: Bk.Quan, +v: Bk.Term, +v2: Bk.Term, +f: Bk.Term, +f2: Bk.Term, +c1: Bk.Term, +c2: Bk.Term, +eu: {w2 == Ev.Term.inst(f2, v2) : Bk.Term}, p_: Th.Pars<ds, t, Bk.Term.Let{q, c1, c2}>, j0: Fl.Behind<ds, ks, c1, v2>, j1: Fl.Behind<ds, ks, c2, f2>) -> Fl.Behind<ds, ks, t, w2>:
  match j0 j1:
    case Fl.Behind{+c12, p0, r0} Fl.Behind{+c22, p1, r1}:
      Fl.Behind{Ev.Term.inst(c22, c12), P.trans(ds, t, Bk.Term.Let{q, c1, c2}, Ev.Term.inst(c22, c12), p_, P.trans(ds, Bk.Term.Let{q, c1, c2}, Bk.Term.Let{q, c12, c2}, Ev.Term.inst(c22, c12), Ps.let_v(ds, q, c2, c1, c12, p0, c1, {==}), P.trans(ds, Bk.Term.Let{q, c12, c2}, Bk.Term.Let{q, c12, c22}, Ev.Term.inst(c22, c12), Ps.let_f(ds, q, c12, c2, c22, p1, c2, {==}), P.one(ds, Bk.Term.Let{q, c12, c22}, Ev.Term.inst(c22, c12), Th.Par.unlet{q, c12, c12, c22, c22, P.refl(ds, c12), P.refl(ds, c22), {==}, {==}})))), (%Equal.sym(Bk.Term, w2, Ev.Term.inst(f2, v2), eu) : W.U<ds, ks, 0n, Ev.Term.inst(c22, c12), _>; W.insts(ds, ks, 0n, c22, f2, c12, v2, r1, r0))}

def back.unlet(+ds: W.Defs(), +ks: W.Names(), -t: Bk.Term, -w2: Bk.Term, +q: Bk.Quan, +v: Bk.Term, +v2: Bk.Term, +f: Bk.Term, +f2: Bk.Term, +eu: {w2 == Ev.Term.inst(f2, v2) : Bk.Term}, vw: Fl.F2<ds, (y => W.U<ds, ks, 0n, y, v>), (z => W.U<ds, ks, 0n, z, f>), (y => z => Bk.Term.Let{q, y, z}), t>, i0: (@y: Bk.Term -> @z: W.U<ds, ks, 0n, y, v> -> Fl.Behind<ds, ks, y, v2>), i1: (@y: Bk.Term -> @z: W.U<ds, ks, 0n, y, f> -> Fl.Behind<ds, ks, y, f2>)) -> Fl.Behind<ds, ks, t, w2>:
  match vw:
    case Fl.F2{+c1, +c2, p_, q0, q1}:
      back.unlet.j(ds, ks, t, w2, q, v, v2, f, f2, c1, c2, eu, p_, i0(c1, q0), i1(c2, q1))

def tolab(+ds: W.Defs(), +ks: W.Names(), -a: Bk.Term, -w: Bk.Term, +k: W.Name(), ew: {Bk.Term.Lab{k} == w : Bk.Term}, r: W.U<ds, ks, 0n, a, w>) -> Th.Pars<ds, a, Bk.Term.Lab{k}>:
  Fl.flip(ds, ks, a, Bk.Term.Lab{k}, (%Equal.sym(Bk.Term, Bk.Term.Lab{k}, w, ew) : W.U<ds, ks, 0n, a, _>; r))

def meets(+ds: W.Defs(), +ks: W.Names(), +a: Bk.Term, +b: Bk.Term, +a2: Bk.Term, +b2: Bk.Term, +ra: W.U<ds, ks, 0n, a, a2>, +rb: W.U<ds, ks, 0n, b, b2>, v: MP.QV<a2, b2>) -> Fl.Behind<ds, ks, Bk.Term.Min{a, b}, Th.Term.qmin(a2, b2)>:
  match v:
    case MP.QV.l2{+ea}:
      Fl.Behind{b, P.trans(ds, Bk.Term.Min{a, b}, Bk.Term.Min{Th.Term.quan(Bk.Quan.Q2{}), b}, b, Ps.min_a(ds, b, a, Th.Term.quan(Bk.Quan.Q2{}), tolab(ds, ks, a, a2, Ev.Quan.name(Bk.Quan.Q2{}), ea, ra), a, {==}), P.one(ds, Bk.Term.Min{Th.Term.quan(Bk.Quan.Q2{}), b}, b, Th.Par.meet{Th.Term.quan(Bk.Quan.Q2{}), Th.Term.quan(Bk.Quan.Q2{}), b, b, P.refl(ds, Th.Term.quan(Bk.Quan.Q2{})), P.refl(ds, b), {==}, {==}})), (%ea : W.U<ds, ks, 0n, b, Th.Term.qmin(_, b2)>; rb)}
    case MP.QV.r2{+eb}:
      Fl.Behind{a, P.trans(ds, Bk.Term.Min{a, b}, Bk.Term.Min{a, Th.Term.quan(Bk.Quan.Q2{})}, a, Ps.min_b(ds, a, b, Th.Term.quan(Bk.Quan.Q2{}), tolab(ds, ks, b, b2, Ev.Quan.name(Bk.Quan.Q2{}), eb, rb), b, {==}), P.one(ds, Bk.Term.Min{a, Th.Term.quan(Bk.Quan.Q2{})}, a, Th.Par.meet{a, a, Th.Term.quan(Bk.Quan.Q2{}), Th.Term.quan(Bk.Quan.Q2{}), P.refl(ds, a), P.refl(ds, Th.Term.quan(Bk.Quan.Q2{})), {==}, MP.qmin_r2(a)})), (%eb : W.U<ds, ks, 0n, a, Th.Term.qmin(a2, _)>; %MP.qmin_r2(a2) : W.U<ds, ks, 0n, a, _>; ra)}
    case MP.QV.l0{+ea}:
      Fl.Behind{Th.Term.quan(Bk.Quan.Q0{}), P.trans(ds, Bk.Term.Min{a, b}, Bk.Term.Min{Th.Term.quan(Bk.Quan.Q0{}), b}, Th.Term.quan(Bk.Quan.Q0{}), Ps.min_a(ds, b, a, Th.Term.quan(Bk.Quan.Q0{}), tolab(ds, ks, a, a2, Ev.Quan.name(Bk.Quan.Q0{}), ea, ra), a, {==}), P.one(ds, Bk.Term.Min{Th.Term.quan(Bk.Quan.Q0{}), b}, Th.Term.quan(Bk.Quan.Q0{}), Th.Par.meet{Th.Term.quan(Bk.Quan.Q0{}), Th.Term.quan(Bk.Quan.Q0{}), b, b, P.refl(ds, Th.Term.quan(Bk.Quan.Q0{})), P.refl(ds, b), {==}, MP.qmin_l0(b)})), (%ea : W.U<ds, ks, 0n, Th.Term.quan(Bk.Quan.Q0{}), Th.Term.qmin(_, b2)>; %MP.qmin_l0(b2) : W.U<ds, ks, 0n, Th.Term.quan(Bk.Quan.Q0{}), _>; W.U.lab{Ev.Quan.name(Bk.Quan.Q0{}), {==}, {==}})}
    case MP.QV.r0{+eb}:
      Fl.Behind{Th.Term.quan(Bk.Quan.Q0{}), P.trans(ds, Bk.Term.Min{a, b}, Bk.Term.Min{a, Th.Term.quan(Bk.Quan.Q0{})}, Th.Term.quan(Bk.Quan.Q0{}), Ps.min_b(ds, a, b, Th.Term.quan(Bk.Quan.Q0{}), tolab(ds, ks, b, b2, Ev.Quan.name(Bk.Quan.Q0{}), eb, rb), b, {==}), P.one(ds, Bk.Term.Min{a, Th.Term.quan(Bk.Quan.Q0{})}, Th.Term.quan(Bk.Quan.Q0{}), Th.Par.meet{a, a, Th.Term.quan(Bk.Quan.Q0{}), Th.Term.quan(Bk.Quan.Q0{}), P.refl(ds, a), P.refl(ds, Th.Term.quan(Bk.Quan.Q0{})), {==}, MP.qmin_r0(a)})), (%eb : W.U<ds, ks, 0n, Th.Term.quan(Bk.Quan.Q0{}), Th.Term.qmin(a2, _)>; %MP.qmin_r0(a2) : W.U<ds, ks, 0n, Th.Term.quan(Bk.Quan.Q0{}), _>; W.U.lab{Ev.Quan.name(Bk.Quan.Q0{}), {==}, {==}})}
    case MP.QV.b1{+ea, +eb}:
      Fl.Behind{Th.Term.quan(Bk.Quan.Q1{}), P.trans(ds, Bk.Term.Min{a, b}, Bk.Term.Min{Th.Term.quan(Bk.Quan.Q1{}), b}, Th.Term.quan(Bk.Quan.Q1{}), Ps.min_a(ds, b, a, Th.Term.quan(Bk.Quan.Q1{}), tolab(ds, ks, a, a2, Ev.Quan.name(Bk.Quan.Q1{}), ea, ra), a, {==}), P.trans(ds, Bk.Term.Min{Th.Term.quan(Bk.Quan.Q1{}), b}, Bk.Term.Min{Th.Term.quan(Bk.Quan.Q1{}), Th.Term.quan(Bk.Quan.Q1{})}, Th.Term.quan(Bk.Quan.Q1{}), Ps.min_b(ds, Th.Term.quan(Bk.Quan.Q1{}), b, Th.Term.quan(Bk.Quan.Q1{}), tolab(ds, ks, b, b2, Ev.Quan.name(Bk.Quan.Q1{}), eb, rb), b, {==}), P.one(ds, Bk.Term.Min{Th.Term.quan(Bk.Quan.Q1{}), Th.Term.quan(Bk.Quan.Q1{})}, Th.Term.quan(Bk.Quan.Q1{}), Th.Par.meet{Th.Term.quan(Bk.Quan.Q1{}), Th.Term.quan(Bk.Quan.Q1{}), Th.Term.quan(Bk.Quan.Q1{}), Th.Term.quan(Bk.Quan.Q1{}), P.refl(ds, Th.Term.quan(Bk.Quan.Q1{})), P.refl(ds, Th.Term.quan(Bk.Quan.Q1{})), {==}, {==}}))), (%ea : W.U<ds, ks, 0n, Th.Term.quan(Bk.Quan.Q1{}), Th.Term.qmin(_, b2)>; %eb : W.U<ds, ks, 0n, Th.Term.quan(Bk.Quan.Q1{}), Th.Term.qmin(Th.Term.quan(Bk.Quan.Q1{}), _)>; W.U.lab{Ev.Quan.name(Bk.Quan.Q1{}), {==}, {==}})}
    case MP.QV.min{+e}:
      Fl.Behind{Bk.Term.Min{a, b}, Th.Pars.refl{{==}}, (%e : W.U<ds, ks, 0n, Bk.Term.Min{a, b}, _>; W.U.min{a, a2, b, b2, ra, rb, {==}, {==}})}

def after(-ds: W.Defs(), -ks: W.Names(), -t: Bk.Term, +m: Bk.Term, -w2: Bk.Term, -x: Bk.Term, eu: {w2 == x : Bk.Term}, p: Th.Pars<ds, t, m>, h: Fl.Behind<ds, ks, m, x>) -> Fl.Behind<ds, ks, t, w2>:
  match h:
    case Fl.Behind{+t2, q, r}:
      Fl.Behind{t2, P.trans(ds, t, m, t2, p, q), (%Equal.sym(Bk.Term, w2, x, eu) : W.U<ds, ks, 0n, t2, _>; r)}

def back.meet.j(+ds: W.Defs(), +ks: W.Names(), -t: Bk.Term, -w2: Bk.Term, +a: Bk.Term, +a2: Bk.Term, +b: Bk.Term, +b2: Bk.Term, +c1: Bk.Term, +c2: Bk.Term, +eu: {w2 == Th.Term.qmin(a2, b2) : Bk.Term}, p_: Th.Pars<ds, t, Bk.Term.Min{c1, c2}>, j0: Fl.Behind<ds, ks, c1, a2>, j1: Fl.Behind<ds, ks, c2, b2>) -> Fl.Behind<ds, ks, t, w2>:
  match j0 j1:
    case Fl.Behind{+c12, p0, r0} Fl.Behind{+c22, p1, r1}:
      after(ds, ks, t, Bk.Term.Min{c12, c22}, w2, Th.Term.qmin(a2, b2), eu, P.trans(ds, t, Bk.Term.Min{c1, c2}, Bk.Term.Min{c12, c22}, p_, P.trans(ds, Bk.Term.Min{c1, c2}, Bk.Term.Min{c12, c2}, Bk.Term.Min{c12, c22}, Ps.min_a(ds, c2, c1, c12, p0, c1, {==}), Ps.min_b(ds, c12, c2, c22, p1, c2, {==}))), meets(ds, ks, c12, c22, a2, b2, r0, r1, MP.QV.of(a2, b2)))

def back.meet(+ds: W.Defs(), +ks: W.Names(), -t: Bk.Term, -w2: Bk.Term, +a: Bk.Term, +a2: Bk.Term, +b: Bk.Term, +b2: Bk.Term, +eu: {w2 == Th.Term.qmin(a2, b2) : Bk.Term}, vw: Fl.F2<ds, (y => W.U<ds, ks, 0n, y, a>), (z => W.U<ds, ks, 0n, z, b>), (y => z => Bk.Term.Min{y, z}), t>, i0: (@y: Bk.Term -> @z: W.U<ds, ks, 0n, y, a> -> Fl.Behind<ds, ks, y, a2>), i1: (@y: Bk.Term -> @z: W.U<ds, ks, 0n, y, b> -> Fl.Behind<ds, ks, y, b2>)) -> Fl.Behind<ds, ks, t, w2>:
  match vw:
    case Fl.F2{+c1, +c2, p_, q0, q1}:
      back.meet.j(ds, ks, t, w2, a, a2, b, b2, c1, c2, eu, p_, i0(c1, q0), i1(c2, q1))

