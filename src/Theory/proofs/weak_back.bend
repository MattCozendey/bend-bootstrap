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
import ./weak_bnode.bend as N

# A step in the part is some steps in the book: the rules that reduce, and all rules
# ==================================================================================

def back.unann.j(+ds: W.Defs(), +ks: W.Names(), -t: Bk.Term, -w2: Bk.Term, +c1: Bk.Term, +c2: Bk.Term, p_: Th.Pars<ds, t, Bk.Term.Ann{c1, c2}>, h: Fl.Behind<ds, ks, c1, w2>) -> Fl.Behind<ds, ks, t, w2>:
  match h:
    case Fl.Behind{+d, p, r}:
      Fl.Behind{d, P.trans(ds, t, Bk.Term.Ann{c1, c2}, d, p_, P.trans(ds, Bk.Term.Ann{c1, c2}, Bk.Term.Ann{d, c2}, d, Ps.ann_x(ds, c2, c1, d, p, c1, {==}), P.one(ds, Bk.Term.Ann{d, c2}, d, Th.Par.unann{d, c2, P.refl(ds, d), {==}}))), r}

def back.unann(+ds: W.Defs(), +ks: W.Names(), -t: Bk.Term, -w2: Bk.Term, +x: Bk.Term, +T: Bk.Term, vw: Fl.F2<ds, (y => W.U<ds, ks, 0n, y, x>), (z => W.U<ds, ks, 0n, z, T>), (y => z => Bk.Term.Ann{y, z}), t>, i0: (@y: Bk.Term -> @z: W.U<ds, ks, 0n, y, x> -> Fl.Behind<ds, ks, y, w2>)) -> Fl.Behind<ds, ks, t, w2>:
  match vw:
    case Fl.F2{+c1, +c2, p_, q0, q1}:
      back.unann.j(ds, ks, t, w2, c1, c2, p_, i0(c1, q0))

def back.beta.j(+ds: W.Defs(), +ks: W.Names(), -t: Bk.Term, -w2: Bk.Term, +q: Bk.Quan, +p: Bk.Quan, +f: Bk.Term, +f2: Bk.Term, +x: Bk.Term, +x2: Bk.Term, +eu: {w2 == Ev.Term.inst(f2, x2) : Bk.Term}, +c1: Bk.Term, +c2: Bk.Term, p_: Th.Pars<ds, t, Bk.Term.App{q, c1, c2}>, +g: Bk.Term, pg: Th.Pars<ds, c1, Bk.Term.Lam{p, g}>, j0: Fl.Behind<ds, ks, g, f2>, j1: Fl.Behind<ds, ks, c2, x2>) -> Fl.Behind<ds, ks, t, w2>:
  match j0 j1:
    case Fl.Behind{+g2, p0, r0} Fl.Behind{+d2, p1, r1}:
      Fl.Behind{Ev.Term.inst(g2, d2), P.trans(ds, t, Bk.Term.App{q, c1, c2}, Ev.Term.inst(g2, d2), p_, P.trans(ds, Bk.Term.App{q, c1, c2}, Bk.Term.App{q, Bk.Term.Lam{p, g2}, c2}, Ev.Term.inst(g2, d2), Ps.app_f(ds, q, c2, c1, Bk.Term.Lam{p, g2}, P.trans(ds, c1, Bk.Term.Lam{p, g}, Bk.Term.Lam{p, g2}, pg, Ps.lam_f(ds, p, g, g2, p0, g, {==})), c1, {==}), P.trans(ds, Bk.Term.App{q, Bk.Term.Lam{p, g2}, c2}, Bk.Term.App{q, Bk.Term.Lam{p, g2}, d2}, Ev.Term.inst(g2, d2), Ps.app_x(ds, q, Bk.Term.Lam{p, g2}, c2, d2, p1, c2, {==}), P.one(ds, Bk.Term.App{q, Bk.Term.Lam{p, g2}, d2}, Ev.Term.inst(g2, d2), Th.Par.beta{q, p, g2, g2, d2, d2, P.refl(ds, g2), P.refl(ds, d2), {==}, {==}})))), (%Equal.sym(Bk.Term, w2, Ev.Term.inst(f2, x2), eu) : W.U<ds, ks, 0n, Ev.Term.inst(g2, d2), _>; W.insts(ds, ks, 0n, g2, f2, d2, x2, r0, r1))}

def back.beta.l(+ds: W.Defs(), +ks: W.Names(), -t: Bk.Term, -w2: Bk.Term, +q: Bk.Quan, +p: Bk.Quan, +f: Bk.Term, +f2: Bk.Term, +x: Bk.Term, +x2: Bk.Term, +eu: {w2 == Ev.Term.inst(f2, x2) : Bk.Term}, +c1: Bk.Term, +c2: Bk.Term, p_: Th.Pars<ds, t, Bk.Term.App{q, c1, c2}>, vw: Fl.F1<ds, (y => W.U<ds, ks, 0n, y, f>), (y => Bk.Term.Lam{p, y}), c1>, i0: (@y: Bk.Term -> @z: W.U<ds, ks, 0n, y, f> -> Fl.Behind<ds, ks, y, f2>), j1: Fl.Behind<ds, ks, c2, x2>) -> Fl.Behind<ds, ks, t, w2>:
  match vw:
    case Fl.F1{+g, pg, q0}:
      back.beta.j(ds, ks, t, w2, q, p, f, f2, x, x2, eu, c1, c2, p_, g, pg, i0(g, q0), j1)

def back.beta(+ds: W.Defs(), +ks: W.Names(), -t: Bk.Term, -w2: Bk.Term, +q: Bk.Quan, +p: Bk.Quan, +f: Bk.Term, +f2: Bk.Term, +x: Bk.Term, +x2: Bk.Term, +eu: {w2 == Ev.Term.inst(f2, x2) : Bk.Term}, vw: Fl.F2<ds, (y => W.U<ds, ks, 0n, y, Bk.Term.Lam{p, f}>), (z => W.U<ds, ks, 0n, z, x>), (y => z => Bk.Term.App{q, y, z}), t>, i0: (@y: Bk.Term -> @z: W.U<ds, ks, 0n, y, f> -> Fl.Behind<ds, ks, y, f2>), i1: (@y: Bk.Term -> @z: W.U<ds, ks, 0n, y, x> -> Fl.Behind<ds, ks, y, x2>)) -> Fl.Behind<ds, ks, t, w2>:
  match vw:
    case Fl.F2{+c1, +c2, p_, q0, q1}:
      back.beta.l(ds, ks, t, w2, q, p, f, f2, x, x2, eu, c1, c2, p_, Fl.flip(ds, ks, c1, Bk.Term.Lam{p, f}, q0), i0, i1(c2, q1))

def back.split.j(+ds: W.Defs(), +ks: W.Names(), -t: Bk.Term, -w2: Bk.Term, +q: Bk.Quan, +r: Bk.Quan, +h: Bk.Term, +h2: Bk.Term, +a: Bk.Term, +a2: Bk.Term, +b: Bk.Term, +b2: Bk.Term, +eu: {w2 == Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(r, q), h2, a2}, b2} : Bk.Term}, +c1: Bk.Term, +c2: Bk.Term, p_: Th.Pars<ds, t, Bk.Term.App{q, c1, c2}>, +g: Bk.Term, +k: Bk.Term, +l: Bk.Term, pg: Th.Pars<ds, c1, Bk.Term.Prj{g}>, pk: Th.Pars<ds, c2, Bk.Term.Tup{r, k, l}>, j0: Fl.Behind<ds, ks, g, h2>, j1: Fl.Behind<ds, ks, k, a2>, j2: Fl.Behind<ds, ks, l, b2>) -> Fl.Behind<ds, ks, t, w2>:
  match j0 j1 j2:
    case Fl.Behind{+g2, p0, r0} Fl.Behind{+k2, p1, r1} Fl.Behind{+l2, p2, r2}:
      Fl.Behind{Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(r, q), g2, k2}, l2}, P.trans(ds, t, Bk.Term.App{q, c1, c2}, Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(r, q), g2, k2}, l2}, p_, P.trans(ds, Bk.Term.App{q, c1, c2}, Bk.Term.App{q, Bk.Term.Prj{g2}, c2}, Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(r, q), g2, k2}, l2}, Ps.app_f(ds, q, c2, c1, Bk.Term.Prj{g2}, P.trans(ds, c1, Bk.Term.Prj{g}, Bk.Term.Prj{g2}, pg, Ps.prj_h(ds, g, g2, p0, g, {==})), c1, {==}), P.trans(ds, Bk.Term.App{q, Bk.Term.Prj{g2}, c2}, Bk.Term.App{q, Bk.Term.Prj{g2}, Bk.Term.Tup{r, k2, l2}}, Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(r, q), g2, k2}, l2}, Ps.app_x(ds, q, Bk.Term.Prj{g2}, c2, Bk.Term.Tup{r, k2, l2}, P.trans(ds, c2, Bk.Term.Tup{r, k, l}, Bk.Term.Tup{r, k2, l2}, pk, P.trans(ds, Bk.Term.Tup{r, k, l}, Bk.Term.Tup{r, k2, l}, Bk.Term.Tup{r, k2, l2}, Ps.tup_a(ds, r, l, k, k2, p1, k, {==}), Ps.tup_b(ds, r, k2, l, l2, p2, l, {==}))), c2, {==}), P.one(ds, Bk.Term.App{q, Bk.Term.Prj{g2}, Bk.Term.Tup{r, k2, l2}}, Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(r, q), g2, k2}, l2}, Th.Par.split{q, r, g2, g2, k2, k2, l2, l2, P.refl(ds, g2), P.refl(ds, k2), P.refl(ds, l2), {==}, {==}})))),
        W.U.app{q, Bk.Term.App{Ev.Quan.fld(r, q), g2, k2}, Bk.Term.App{Ev.Quan.fld(r, q), h2, a2}, l2, b2, W.U.app{Ev.Quan.fld(r, q), g2, h2, k2, a2, r0, r1, {==}, {==}}, r2, {==}, eu}}

def back.split.l(+ds: W.Defs(), +ks: W.Names(), -t: Bk.Term, -w2: Bk.Term, +q: Bk.Quan, +r: Bk.Quan, +h: Bk.Term, +h2: Bk.Term, +a: Bk.Term, +a2: Bk.Term, +b: Bk.Term, +b2: Bk.Term, +eu: {w2 == Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(r, q), h2, a2}, b2} : Bk.Term}, +c1: Bk.Term, +c2: Bk.Term, p_: Th.Pars<ds, t, Bk.Term.App{q, c1, c2}>, vw: Fl.F1<ds, (y => W.U<ds, ks, 0n, y, h>), (y => Bk.Term.Prj{y}), c1>, vz: Fl.F2<ds, (y => W.U<ds, ks, 0n, y, a>), (z => W.U<ds, ks, 0n, z, b>), (y => z => Bk.Term.Tup{r, y, z}), c2>, i0: (@y: Bk.Term -> @z: W.U<ds, ks, 0n, y, h> -> Fl.Behind<ds, ks, y, h2>), i1: (@y: Bk.Term -> @z: W.U<ds, ks, 0n, y, a> -> Fl.Behind<ds, ks, y, a2>), i2: (@y: Bk.Term -> @z: W.U<ds, ks, 0n, y, b> -> Fl.Behind<ds, ks, y, b2>)) -> Fl.Behind<ds, ks, t, w2>:
  match vw vz:
    case Fl.F1{+g, pg, q0} Fl.F2{+k, +l, pk, q1, q2}:
      back.split.j(ds, ks, t, w2, q, r, h, h2, a, a2, b, b2, eu, c1, c2, p_, g, k, l, pg, pk, i0(g, q0), i1(k, q1), i2(l, q2))

def back.split(+ds: W.Defs(), +ks: W.Names(), -t: Bk.Term, -w2: Bk.Term, +q: Bk.Quan, +r: Bk.Quan, +h: Bk.Term, +h2: Bk.Term, +a: Bk.Term, +a2: Bk.Term, +b: Bk.Term, +b2: Bk.Term, +eu: {w2 == Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(r, q), h2, a2}, b2} : Bk.Term}, vw: Fl.F2<ds, (y => W.U<ds, ks, 0n, y, Bk.Term.Prj{h}>), (z => W.U<ds, ks, 0n, z, Bk.Term.Tup{r, a, b}>), (y => z => Bk.Term.App{q, y, z}), t>, i0: (@y: Bk.Term -> @z: W.U<ds, ks, 0n, y, h> -> Fl.Behind<ds, ks, y, h2>), i1: (@y: Bk.Term -> @z: W.U<ds, ks, 0n, y, a> -> Fl.Behind<ds, ks, y, a2>), i2: (@y: Bk.Term -> @z: W.U<ds, ks, 0n, y, b> -> Fl.Behind<ds, ks, y, b2>)) -> Fl.Behind<ds, ks, t, w2>:
  match vw:
    case Fl.F2{+c1, +c2, p_, q0, q1}:
      back.split.l(ds, ks, t, w2, q, r, h, h2, a, a2, b, b2, eu, c1, c2, p_, Fl.flip(ds, ks, c1, Bk.Term.Prj{h}, q0), Fl.flip(ds, ks, c2, Bk.Term.Tup{r, a, b}, q1), i0, i1, i2)

def back.hit.j(+ds: W.Defs(), +ks: W.Names(), -t: Bk.Term, -w2: Bk.Term, +q: Bk.Quan, +k: W.Name(), +h: Bk.Term, +m: Bk.Term, +c1: Bk.Term, +c2: Bk.Term, p_: Th.Pars<ds, t, Bk.Term.App{q, c1, c2}>, +g: Bk.Term, +l: Bk.Term, pg: Th.Pars<ds, c1, Bk.Term.Mat{k, g, l}>, pk: Th.Pars<ds, c2, Bk.Term.Lab{k}>, j0: Fl.Behind<ds, ks, g, w2>) -> Fl.Behind<ds, ks, t, w2>:
  match j0:
    case Fl.Behind{+g2, p0, r0}:
      Fl.Behind{g2, P.trans(ds, t, Bk.Term.App{q, c1, c2}, g2, p_, P.trans(ds, Bk.Term.App{q, c1, c2}, Bk.Term.App{q, Bk.Term.Mat{k, g2, l}, c2}, g2, Ps.app_f(ds, q, c2, c1, Bk.Term.Mat{k, g2, l}, P.trans(ds, c1, Bk.Term.Mat{k, g, l}, Bk.Term.Mat{k, g2, l}, pg, Ps.mat_h(ds, k, l, g, g2, p0, g, {==})), c1, {==}), P.trans(ds, Bk.Term.App{q, Bk.Term.Mat{k, g2, l}, c2}, Bk.Term.App{q, Bk.Term.Mat{k, g2, l}, Bk.Term.Lab{k}}, g2, Ps.app_x(ds, q, Bk.Term.Mat{k, g2, l}, c2, Bk.Term.Lab{k}, pk, c2, {==}), P.one(ds, Bk.Term.App{q, Bk.Term.Mat{k, g2, l}, Bk.Term.Lab{k}}, g2, Th.Par.hit{q, k, g2, l, P.refl(ds, g2), {==}})))), r0}

def back.hit.l(+ds: W.Defs(), +ks: W.Names(), -t: Bk.Term, -w2: Bk.Term, +q: Bk.Quan, +k: W.Name(), +h: Bk.Term, +m: Bk.Term, +c1: Bk.Term, +c2: Bk.Term, p_: Th.Pars<ds, t, Bk.Term.App{q, c1, c2}>, vw: Fl.F2<ds, (y => W.U<ds, ks, 0n, y, h>), (z => W.U<ds, ks, 0n, z, m>), (y => z => Bk.Term.Mat{k, y, z}), c1>, pk: Th.Pars<ds, c2, Bk.Term.Lab{k}>, i0: (@y: Bk.Term -> @z: W.U<ds, ks, 0n, y, h> -> Fl.Behind<ds, ks, y, w2>)) -> Fl.Behind<ds, ks, t, w2>:
  match vw:
    case Fl.F2{+g, +l, pg, q0, q1}:
      back.hit.j(ds, ks, t, w2, q, k, h, m, c1, c2, p_, g, l, pg, pk, i0(g, q0))

def back.hit(+ds: W.Defs(), +ks: W.Names(), -t: Bk.Term, -w2: Bk.Term, +q: Bk.Quan, +k: W.Name(), +h: Bk.Term, +m: Bk.Term, vw: Fl.F2<ds, (y => W.U<ds, ks, 0n, y, Bk.Term.Mat{k, h, m}>), (z => W.U<ds, ks, 0n, z, Bk.Term.Lab{k}>), (y => z => Bk.Term.App{q, y, z}), t>, i0: (@y: Bk.Term -> @z: W.U<ds, ks, 0n, y, h> -> Fl.Behind<ds, ks, y, w2>)) -> Fl.Behind<ds, ks, t, w2>:
  match vw:
    case Fl.F2{+c1, +c2, p_, q0, q1}:
      back.hit.l(ds, ks, t, w2, q, k, h, m, c1, c2, p_, Fl.flip(ds, ks, c1, Bk.Term.Mat{k, h, m}, q0), Fl.flip(ds, ks, c2, Bk.Term.Lab{k}, q1), i0)

def back.miss.j(+ds: W.Defs(), +ks: W.Names(), -t: Bk.Term, -w2: Bk.Term, +q: Bk.Quan, +j: W.Name(), +k: W.Name(), +h: Bk.Term, +m: Bk.Term, +m2: Bk.Term, +ne: {Sd.Name.is_eq(j, k) == False{} : Bool}, +eu: {w2 == Bk.Term.App{q, m2, Bk.Term.Lab{j}} : Bk.Term}, +c1: Bk.Term, +c2: Bk.Term, p_: Th.Pars<ds, t, Bk.Term.App{q, c1, c2}>, +g: Bk.Term, +l: Bk.Term, pg: Th.Pars<ds, c1, Bk.Term.Mat{k, g, l}>, pk: Th.Pars<ds, c2, Bk.Term.Lab{j}>, j0: Fl.Behind<ds, ks, l, m2>) -> Fl.Behind<ds, ks, t, w2>:
  match j0:
    case Fl.Behind{+g2, p0, r0}:
      Fl.Behind{Bk.Term.App{q, g2, Bk.Term.Lab{j}}, P.trans(ds, t, Bk.Term.App{q, c1, c2}, Bk.Term.App{q, g2, Bk.Term.Lab{j}}, p_, P.trans(ds, Bk.Term.App{q, c1, c2}, Bk.Term.App{q, Bk.Term.Mat{k, g, g2}, c2}, Bk.Term.App{q, g2, Bk.Term.Lab{j}}, Ps.app_f(ds, q, c2, c1, Bk.Term.Mat{k, g, g2}, P.trans(ds, c1, Bk.Term.Mat{k, g, l}, Bk.Term.Mat{k, g, g2}, pg, Ps.mat_m(ds, k, g, l, g2, p0, l, {==})), c1, {==}), P.trans(ds, Bk.Term.App{q, Bk.Term.Mat{k, g, g2}, c2}, Bk.Term.App{q, Bk.Term.Mat{k, g, g2}, Bk.Term.Lab{j}}, Bk.Term.App{q, g2, Bk.Term.Lab{j}}, Ps.app_x(ds, q, Bk.Term.Mat{k, g, g2}, c2, Bk.Term.Lab{j}, pk, c2, {==}), P.one(ds, Bk.Term.App{q, Bk.Term.Mat{k, g, g2}, Bk.Term.Lab{j}}, Bk.Term.App{q, g2, Bk.Term.Lab{j}}, Th.Par.miss{q, j, k, g, g2, g2, P.refl(ds, g2), ne, {==}, {==}})))), W.U.app{q, g2, m2, Bk.Term.Lab{j}, Bk.Term.Lab{j}, r0, W.U.lab{j, {==}, {==}}, {==}, eu}}

def back.miss.l(+ds: W.Defs(), +ks: W.Names(), -t: Bk.Term, -w2: Bk.Term, +q: Bk.Quan, +j: W.Name(), +k: W.Name(), +h: Bk.Term, +m: Bk.Term, +m2: Bk.Term, +ne: {Sd.Name.is_eq(j, k) == False{} : Bool}, +eu: {w2 == Bk.Term.App{q, m2, Bk.Term.Lab{j}} : Bk.Term}, +c1: Bk.Term, +c2: Bk.Term, p_: Th.Pars<ds, t, Bk.Term.App{q, c1, c2}>, vw: Fl.F2<ds, (y => W.U<ds, ks, 0n, y, h>), (z => W.U<ds, ks, 0n, z, m>), (y => z => Bk.Term.Mat{k, y, z}), c1>, pk: Th.Pars<ds, c2, Bk.Term.Lab{j}>, i0: (@y: Bk.Term -> @z: W.U<ds, ks, 0n, y, m> -> Fl.Behind<ds, ks, y, m2>)) -> Fl.Behind<ds, ks, t, w2>:
  match vw:
    case Fl.F2{+g, +l, pg, q0, q1}:
      back.miss.j(ds, ks, t, w2, q, j, k, h, m, m2, ne, eu, c1, c2, p_, g, l, pg, pk, i0(l, q1))

def back.miss(+ds: W.Defs(), +ks: W.Names(), -t: Bk.Term, -w2: Bk.Term, +q: Bk.Quan, +j: W.Name(), +k: W.Name(), +h: Bk.Term, +m: Bk.Term, +m2: Bk.Term, +ne: {Sd.Name.is_eq(j, k) == False{} : Bool}, +eu: {w2 == Bk.Term.App{q, m2, Bk.Term.Lab{j}} : Bk.Term}, vw: Fl.F2<ds, (y => W.U<ds, ks, 0n, y, Bk.Term.Mat{k, h, m}>), (z => W.U<ds, ks, 0n, z, Bk.Term.Lab{j}>), (y => z => Bk.Term.App{q, y, z}), t>, i0: (@y: Bk.Term -> @z: W.U<ds, ks, 0n, y, m> -> Fl.Behind<ds, ks, y, m2>)) -> Fl.Behind<ds, ks, t, w2>:
  match vw:
    case Fl.F2{+c1, +c2, p_, q0, q1}:
      back.miss.l(ds, ks, t, w2, q, j, k, h, m, m2, ne, eu, c1, c2, p_, Fl.flip(ds, ks, c1, Bk.Term.Mat{k, h, m}, q0), Fl.flip(ds, ks, c2, Bk.Term.Lab{j}, q1), i0)

def back.cast.j(+ds: W.Defs(), +ks: W.Names(), -t: Bk.Term, -w2: Bk.Term, +c1: Bk.Term, +c2: Bk.Term, +c3: Bk.Term, p_: Th.Pars<ds, t, Bk.Term.Rwt{c1, c2, c3}>, pe: Th.Pars<ds, c1, Bk.Term.Rfl{}>, j0: Fl.Behind<ds, ks, c3, w2>) -> Fl.Behind<ds, ks, t, w2>:
  match j0:
    case Fl.Behind{+g2, p0, r0}:
      Fl.Behind{g2, P.trans(ds, t, Bk.Term.Rwt{c1, c2, c3}, g2, p_, P.trans(ds, Bk.Term.Rwt{c1, c2, c3}, Bk.Term.Rwt{Bk.Term.Rfl{}, c2, c3}, g2, Ps.rwt_e(ds, c2, c3, c1, Bk.Term.Rfl{}, pe, c1, {==}), P.trans(ds, Bk.Term.Rwt{Bk.Term.Rfl{}, c2, c3}, Bk.Term.Rwt{Bk.Term.Rfl{}, c2, g2}, g2, Ps.rwt_f(ds, Bk.Term.Rfl{}, c2, c3, g2, p0, c3, {==}), P.one(ds, Bk.Term.Rwt{Bk.Term.Rfl{}, c2, g2}, g2, Th.Par.cast{c2, g2, P.refl(ds, g2), {==}})))), r0}

def back.cast(+ds: W.Defs(), +ks: W.Names(), -t: Bk.Term, -w2: Bk.Term, +P0: Bk.Term, +f: Bk.Term, vw: Fl.F3<ds, (y => W.U<ds, ks, 0n, y, Bk.Term.Rfl{}>), (z => W.U<ds, ks, 0n, z, P0>), (o => W.U<ds, ks, 0n, o, f>), (y => z => o => Bk.Term.Rwt{y, z, o}), t>, i0: (@y: Bk.Term -> @z: W.U<ds, ks, 0n, y, f> -> Fl.Behind<ds, ks, y, w2>)) -> Fl.Behind<ds, ks, t, w2>:
  match vw:
    case Fl.F3{+c1, +c2, +c3, p_, q0, q1, q2}:
      back.cast.j(ds, ks, t, w2, c1, c2, c3, p_, Fl.flip(ds, ks, c1, Bk.Term.Rfl{}, q0), i0(c3, q2))

# a term that stays
def back.stay(-ds: W.Defs(), -ks: W.Names(), +t: Bk.Term, -w: Bk.Term, -w2: Bk.Term, -c: Bk.Term, ew: {w == c : Bk.Term}, eu: {w2 == c : Bk.Term}, r: W.U<ds, ks, 0n, t, w>) -> Fl.Behind<ds, ks, t, w2>:
  Fl.Behind{t, Th.Pars.refl{{==}}, (%Equal.sym(Bk.Term, w2, c, eu) : W.U<ds, ks, 0n, t, _>; %ew : W.U<ds, ks, 0n, t, _>; r)}

# a kept name has its def of the book; a new name has no def in the part
def back.delta.g(+ds: W.Defs(), +ks: W.Names(), -t: Bk.Term, -w2: Bk.Term, +u1: Bk.Term, +e1: {u1 == w2 : Bk.Term}, +hw: {Sl.Defs.within(D.Defs.keep(ds, ks), ks) == True{} : Bool}, +k: W.Name(), +nm: W.Name(), +T: Bk.Term, +o: Bool, +eg: {Ev.Book.get(D.Defs.keep(ds, ks), k) == Some{Bk.Def{nm, T, u1, o}} : Maybe<Bk.Def>}, +ec: {Th.Term.is_closed(u1, 0n) == True{} : Bool}, vw: Fl.FRef<ds, ks, k, t>) -> Fl.Behind<ds, ks, t, w2>:
  match vw:
    case Fl.FRef.old{hk, p_}:
      Fl.Behind{u1, P.trans(ds, t, Bk.Term.Ref{k}, u1, p_, P.one(ds, Bk.Term.Ref{k}, u1, Th.Par.delta{k, nm, T, o, Pb.get_part(ds, ks, k, Bk.Def{nm, T, u1, o}, eg), ec, {==}})), (%e1 : W.U<ds, ks, 0n, u1, _>; Hi.same(u1, ds, ks, 0n, K.and.r(Sl.Term.within(T, ks), Sl.Term.within(u1, ks), V.in_def(ds, ks, k, nm, T, u1, o, hw, eg))))}
    case Fl.FRef.hid{hk}:
      K.ft(Fl.Behind<ds, ks, t, w2>, Equal.trans(Bool, True{}, Th.Names.has(ks, k), False{}, Equal.sym(Bool, Th.Names.has(ks, k), True{}, Pb.get_has(ds, ks, k, Bk.Def{nm, T, u1, o}, eg)), hk))

def back.delta(+ds: W.Defs(), +ks: W.Names(), -t: Bk.Term, -w2: Bk.Term, g: MP.Got<w2>, +hw: {Sl.Defs.within(D.Defs.keep(ds, ks), ks) == True{} : Bool}, +k: W.Name(), +nm: W.Name(), +T: Bk.Term, +o: Bool, +eg: {Ev.Book.get(D.Defs.keep(ds, ks), k) == Some{Bk.Def{nm, T, w2, o}} : Maybe<Bk.Def>}, +ec: {Th.Term.is_closed(w2, 0n) == True{} : Bool}, vw: Fl.FRef<ds, ks, k, t>) -> Fl.Behind<ds, ks, t, w2>:
  match g:
    case MP.Got{+u1, +e1}:
      back.delta.g(ds, ks, t, w2, u1, e1, hw, k, nm, T, o, (%Equal.sym(Bk.Term, u1, w2, e1) : {Ev.Book.get(D.Defs.keep(ds, ks), k) == Some{Bk.Def{nm, T, _, o}} : Maybe<Bk.Def>}; eg), (%Equal.sym(Bk.Term, u1, w2, e1) : {Th.Term.is_closed(_, 0n) == True{} : Bool}; ec), vw)

# All rules
# ---------

def back(+ds: W.Defs(), +ks: W.Names(), +hw: {Sl.Defs.within(D.Defs.keep(ds, ks), ks) == True{} : Bool}, -w: Bk.Term, -w2: Bk.Term, s: MP.Step<D.Defs.keep(ds, ks), w, w2>, +t: Bk.Term, q: W.U<ds, ks, 0n, t, w>) -> Fl.Behind<ds, ks, t, w2>:
  match s:
    case MP.Step.var{+i, et, eu}:
      back.stay(ds, ks, t, w, w2, Bk.Term.Var{i}, et, eu, q)
    case MP.Step.enu{+ns, et, eu}:
      back.stay(ds, ks, t, w, w2, Bk.Term.Enu{ns}, et, eu, q)
    case MP.Step.lab{+k, et, eu}:
      back.stay(ds, ks, t, w, w2, Bk.Term.Lab{k}, et, eu, q)
    case MP.Step.rfl{et, eu}:
      back.stay(ds, ks, t, w, w2, Bk.Term.Rfl{}, et, eu, q)
    case MP.Step.efq{et, eu}:
      back.stay(ds, ks, t, w, w2, Bk.Term.Efq{}, et, eu, q)
    case MP.Step.ref{+k, et, eu}:
      back.stay(ds, ks, t, w, w2, Bk.Term.Ref{k}, et, eu, q)
    case MP.Step.ann{+x, +x2, +T, +T2, px, pT, +et, +eu}:
      N.back.ann(ds, ks, t, w2, x, x2, T, T2, eu, (%et : Fl.Flip(ds, ks, t, _); Fl.flip(ds, ks, t, w, q)), y => z => back(ds, ks, hw, x, x2, px, y, z), y => z => back(ds, ks, hw, T, T2, pT, y, z))
    case MP.Step.lett{+q0, +v, +v2, +f, +f2, pv, pf, +et, +eu}:
      N.back.lett(ds, ks, t, w2, q0, v, v2, f, f2, eu, (%et : Fl.Flip(ds, ks, t, _); Fl.flip(ds, ks, t, w, q)), y => z => back(ds, ks, hw, v, v2, pv, y, z), y => z => back(ds, ks, hw, f, f2, pf, y, z))
    case MP.Step.typ{+g, +g2, pg, +et, +eu}:
      N.back.typ(ds, ks, t, w2, g, g2, eu, (%et : Fl.Flip(ds, ks, t, _); Fl.flip(ds, ks, t, w, q)), y => z => back(ds, ks, hw, g, g2, pg, y, z))
    case MP.Step.min{+a, +a2, +b, +b2, pa, pb, +et, +eu}:
      N.back.min(ds, ks, t, w2, a, a2, b, b2, eu, (%et : Fl.Flip(ds, ks, t, _); Fl.flip(ds, ks, t, w, q)), y => z => back(ds, ks, hw, a, a2, pa, y, z), y => z => back(ds, ks, hw, b, b2, pb, y, z))
    case MP.Step.all{+q0, +A, +A2, +B, +B2, pA, pB, +et, +eu}:
      N.back.all(ds, ks, t, w2, q0, A, A2, B, B2, eu, (%et : Fl.Flip(ds, ks, t, _); Fl.flip(ds, ks, t, w, q)), y => z => back(ds, ks, hw, A, A2, pA, y, z), y => z => back(ds, ks, hw, B, B2, pB, y, z))
    case MP.Step.lam{+q0, +p, +f, +f2, pf, +ep, +et, +eu}:
      N.back.lam(ds, ks, t, w2, q0, p, ep, f, f2, eu, (%et : Fl.Flip(ds, ks, t, _); Fl.flip(ds, ks, t, w, q)), y => z => back(ds, ks, hw, f, f2, pf, y, z))
    case MP.Step.app{+q0, +f, +f2, +x, +x2, pf, px, +et, +eu}:
      N.back.app(ds, ks, t, w2, q0, f, f2, x, x2, eu, (%et : Fl.Flip(ds, ks, t, _); Fl.flip(ds, ks, t, w, q)), y => z => back(ds, ks, hw, f, f2, pf, y, z), y => z => back(ds, ks, hw, x, x2, px, y, z))
    case MP.Step.sig{+q0, +A, +A2, +B, +B2, pA, pB, +et, +eu}:
      N.back.sig(ds, ks, t, w2, q0, A, A2, B, B2, eu, (%et : Fl.Flip(ds, ks, t, _); Fl.flip(ds, ks, t, w, q)), y => z => back(ds, ks, hw, A, A2, pA, y, z), y => z => back(ds, ks, hw, B, B2, pB, y, z))
    case MP.Step.tup{+q0, +a, +a2, +b, +b2, pa, pb, +et, +eu}:
      N.back.tup(ds, ks, t, w2, q0, a, a2, b, b2, eu, (%et : Fl.Flip(ds, ks, t, _); Fl.flip(ds, ks, t, w, q)), y => z => back(ds, ks, hw, a, a2, pa, y, z), y => z => back(ds, ks, hw, b, b2, pb, y, z))
    case MP.Step.prj{+h, +h2, ph, +et, +eu}:
      N.back.prj(ds, ks, t, w2, h, h2, eu, (%et : Fl.Flip(ds, ks, t, _); Fl.flip(ds, ks, t, w, q)), y => z => back(ds, ks, hw, h, h2, ph, y, z))
    case MP.Step.mat{+k, +h, +h2, +m, +m2, ph, pm, +et, +eu}:
      N.back.mat(ds, ks, t, w2, k, h, h2, m, m2, eu, (%et : Fl.Flip(ds, ks, t, _); Fl.flip(ds, ks, t, w, q)), y => z => back(ds, ks, hw, h, h2, ph, y, z), y => z => back(ds, ks, hw, m, m2, pm, y, z))
    case MP.Step.eql{+a, +a2, +b, +b2, +T, +T2, pa, pb, pT, +et, +eu}:
      N.back.eql(ds, ks, t, w2, a, a2, b, b2, T, T2, eu, (%et : Fl.Flip(ds, ks, t, _); Fl.flip(ds, ks, t, w, q)), y => z => back(ds, ks, hw, a, a2, pa, y, z), y => z => back(ds, ks, hw, b, b2, pb, y, z), y => z => back(ds, ks, hw, T, T2, pT, y, z))
    case MP.Step.rwt{+e, +e2, +P, +P2, +f, +f2, pe, pP, pf, +et, +eu}:
      N.back.rwt(ds, ks, t, w2, e, e2, P, P2, f, f2, eu, (%et : Fl.Flip(ds, ks, t, _); Fl.flip(ds, ks, t, w, q)), y => z => back(ds, ks, hw, e, e2, pe, y, z), y => z => back(ds, ks, hw, P, P2, pP, y, z), y => z => back(ds, ks, hw, f, f2, pf, y, z))
    case MP.Step.delta{+k, +nm, +T, +o, +eg, +ec, +et}:
      back.delta(ds, ks, t, w2, MP.Got.of(w2, Ev.Book.get(D.Defs.keep(ds, ks), k), nm, T, o, eg), hw, k, nm, T, o, eg, ec, (%et : Fl.Flip(ds, ks, t, _); Fl.flip(ds, ks, t, w, q)))
    case MP.Step.unann{+x, +T, px, +et}:
      back.unann(ds, ks, t, w2, x, T, (%et : Fl.Flip(ds, ks, t, _); Fl.flip(ds, ks, t, w, q)), y => z => back(ds, ks, hw, x, w2, px, y, z))
    case MP.Step.unlet{+q0, +v, +v2, +f, +f2, pv, pf, +et, +eu}:
      N.back.unlet(ds, ks, t, w2, q0, v, v2, f, f2, eu, (%et : Fl.Flip(ds, ks, t, _); Fl.flip(ds, ks, t, w, q)), y => z => back(ds, ks, hw, v, v2, pv, y, z), y => z => back(ds, ks, hw, f, f2, pf, y, z))
    case MP.Step.beta{+q0, +p, +f, +f2, +x, +x2, pf, px, +et, +eu}:
      back.beta(ds, ks, t, w2, q0, p, f, f2, x, x2, eu, (%et : Fl.Flip(ds, ks, t, _); Fl.flip(ds, ks, t, w, q)), y => z => back(ds, ks, hw, f, f2, pf, y, z), y => z => back(ds, ks, hw, x, x2, px, y, z))
    case MP.Step.split{+q0, +r, +h, +h2, +a, +a2, +b, +b2, ph, pa, pb, +et, +eu}:
      back.split(ds, ks, t, w2, q0, r, h, h2, a, a2, b, b2, eu, (%et : Fl.Flip(ds, ks, t, _); Fl.flip(ds, ks, t, w, q)), y => z => back(ds, ks, hw, h, h2, ph, y, z), y => z => back(ds, ks, hw, a, a2, pa, y, z), y => z => back(ds, ks, hw, b, b2, pb, y, z))
    case MP.Step.hit{+q0, +k, +h, +m, ph, +et}:
      back.hit(ds, ks, t, w2, q0, k, h, m, (%et : Fl.Flip(ds, ks, t, _); Fl.flip(ds, ks, t, w, q)), y => z => back(ds, ks, hw, h, w2, ph, y, z))
    case MP.Step.miss{+q0, +j, +k, +h, +m, +m2, pm, +ne, +et, +eu}:
      back.miss(ds, ks, t, w2, q0, j, k, h, m, m2, ne, eu, (%et : Fl.Flip(ds, ks, t, _); Fl.flip(ds, ks, t, w, q)), y => z => back(ds, ks, hw, m, m2, pm, y, z))
    case MP.Step.cast{+P0, +f, pf, +et}:
      back.cast(ds, ks, t, w2, P0, f, (%et : Fl.Flip(ds, ks, t, _); Fl.flip(ds, ks, t, w, q)), y => z => back(ds, ks, hw, f, w2, pf, y, z))
    case MP.Step.meet{+a, +a2, +b, +b2, pa, pb, +et, +eu}:
      N.back.meet(ds, ks, t, w2, a, a2, b, b2, eu, (%et : Fl.Flip(ds, ks, t, _); Fl.flip(ds, ks, t, w, q)), y => z => back(ds, ks, hw, a, a2, pa, y, z), y => z => back(ds, ks, hw, b, b2, pb, y, z))

# Runs of steps
# -------------

def backs.add(-ds: W.Defs(), -ks: W.Names(), -t: Bk.Term, +m: Bk.Term, -w2: Bk.Term, p: Th.Pars<ds, t, m>, h: Fl.Behind<ds, ks, m, w2>) -> Fl.Behind<ds, ks, t, w2>:
  match h:
    case Fl.Behind{+t2, q, r}:
      Fl.Behind{t2, P.trans(ds, t, m, t2, p, q), r}

def backs.on(-ds: W.Defs(), -ks: W.Names(), -t: Bk.Term, -m: Bk.Term, -w2: Bk.Term, h: Fl.Behind<ds, ks, t, m>, go: @y: Bk.Term -> @z: W.U<ds, ks, 0n, y, m> -> Fl.Behind<ds, ks, y, w2>) -> Fl.Behind<ds, ks, t, w2>:
  match h:
    case Fl.Behind{+t2, p, r}:
      backs.add(ds, ks, t, t2, w2, p, go(t2, r))

# steps of w in the part are steps of t in the book
def backs(+ds: W.Defs(), +ks: W.Names(), +hw: {Sl.Defs.within(D.Defs.keep(ds, ks), ks) == True{} : Bool}, -w: Bk.Term, -w2: Bk.Term, r: MF.Run<D.Defs.keep(ds, ks), w, w2>, +t: Bk.Term, q: W.U<ds, ks, 0n, t, w>) -> Fl.Behind<ds, ks, t, w2>:
  match r:
    case MF.Run.refl{e}:
      Fl.Behind{t, Th.Pars.refl{{==}}, (%e : W.U<ds, ks, 0n, t, _>; q)}
    case MF.Run.step{+m, p, rest}:
      backs.on(ds, ks, t, m, w2, back(ds, ks, hw, w, m, p, t, q), y => z => backs(ds, ks, hw, m, w2, rest, y, z))
