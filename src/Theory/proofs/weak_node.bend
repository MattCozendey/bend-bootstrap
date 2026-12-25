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
import ./par.bend as P
import ./weak_rel.bend as W
import ./weak_hide.bend as Hi
import ./weak_view.bend as V

# A step in the book is a step in the part
# ========================================
#
# fwd: when U relates t and w at 1n+n, a step of t in the book ds is a step of w in the part, and U holds
# after it at n. The cases are made by a script from the rules of MP.Step.

type Ahead<-ds: W.Defs(), -ks: W.Names(), -n: Nat, -u: Bk.Term, -w: Bk.Term> is Data:
  Ahead{w2: Bk.Term, p: MP.Step<D.Defs.keep(ds, ks), w, w2>, r: W.U<ds, ks, n, u, w2>}

def fwd.ann.j(+ds: W.Defs(), +ks: W.Names(), +n: Nat, -u: Bk.Term, -w: Bk.Term, +x: Bk.Term, +x2: Bk.Term, +T: Bk.Term, +T2: Bk.Term, +c1: Bk.Term, +c2: Bk.Term, +eu: {u == Bk.Term.Ann{x2, T2} : Bk.Term}, +e_: {w == Bk.Term.Ann{c1, c2} : Bk.Term}, j0: Ahead<ds, ks, n, x2, c1>, j1: Ahead<ds, ks, n, T2, c2>) -> Ahead<ds, ks, n, u, w>:
  match j0 j1:
    case Ahead{+c12, +p0, +r0} Ahead{+c22, +p1, +r1}:
      Ahead{Bk.Term.Ann{c12, c22}, MP.Step.ann{c1, c12, c2, c22, p0, p1, e_, {==}}, W.U.ann{x2, c12, T2, c22, r0, r1, eu, {==}}}

def fwd.ann(+ds: W.Defs(), +ks: W.Names(), +n: Nat, -u: Bk.Term, -w: Bk.Term, +x: Bk.Term, +x2: Bk.Term, +T: Bk.Term, +T2: Bk.Term, +eu: {u == Bk.Term.Ann{x2, T2} : Bk.Term}, vw: V.V2<(y => W.U<ds, ks, 1n+n, x, y>), (z => W.U<ds, ks, 1n+n, T, z>), (y => z => Bk.Term.Ann{y, z}), w>, i0: (@y: Bk.Term -> @z: W.U<ds, ks, 1n+n, x, y> -> Ahead<ds, ks, n, x2, y>), i1: (@y: Bk.Term -> @z: W.U<ds, ks, 1n+n, T, y> -> Ahead<ds, ks, n, T2, y>)) -> Ahead<ds, ks, n, u, w>:
  match vw:
    case V.V2{+c1, +c2, q0, q1, +e_}:
      fwd.ann.j(ds, ks, n, u, w, x, x2, T, T2, c1, c2, eu, e_, i0(c1, q0), i1(c2, q1))

def fwd.lett.j(+ds: W.Defs(), +ks: W.Names(), +n: Nat, -u: Bk.Term, -w: Bk.Term, +q: Bk.Quan, +v: Bk.Term, +v2: Bk.Term, +f: Bk.Term, +f2: Bk.Term, +c1: Bk.Term, +c2: Bk.Term, +eu: {u == Bk.Term.Let{q, v2, f2} : Bk.Term}, +e_: {w == Bk.Term.Let{q, c1, c2} : Bk.Term}, j0: Ahead<ds, ks, n, v2, c1>, j1: Ahead<ds, ks, n, f2, c2>) -> Ahead<ds, ks, n, u, w>:
  match j0 j1:
    case Ahead{+c12, +p0, +r0} Ahead{+c22, +p1, +r1}:
      Ahead{Bk.Term.Let{q, c12, c22}, MP.Step.lett{q, c1, c12, c2, c22, p0, p1, e_, {==}}, W.U.lett{q, v2, c12, f2, c22, r0, r1, eu, {==}}}

def fwd.lett(+ds: W.Defs(), +ks: W.Names(), +n: Nat, -u: Bk.Term, -w: Bk.Term, +q: Bk.Quan, +v: Bk.Term, +v2: Bk.Term, +f: Bk.Term, +f2: Bk.Term, +eu: {u == Bk.Term.Let{q, v2, f2} : Bk.Term}, vw: V.V2<(y => W.U<ds, ks, 1n+n, v, y>), (z => W.U<ds, ks, 1n+n, f, z>), (y => z => Bk.Term.Let{q, y, z}), w>, i0: (@y: Bk.Term -> @z: W.U<ds, ks, 1n+n, v, y> -> Ahead<ds, ks, n, v2, y>), i1: (@y: Bk.Term -> @z: W.U<ds, ks, 1n+n, f, y> -> Ahead<ds, ks, n, f2, y>)) -> Ahead<ds, ks, n, u, w>:
  match vw:
    case V.V2{+c1, +c2, q0, q1, +e_}:
      fwd.lett.j(ds, ks, n, u, w, q, v, v2, f, f2, c1, c2, eu, e_, i0(c1, q0), i1(c2, q1))

def fwd.typ.j(+ds: W.Defs(), +ks: W.Names(), +n: Nat, -u: Bk.Term, -w: Bk.Term, +g: Bk.Term, +g2: Bk.Term, +c1: Bk.Term, +eu: {u == Bk.Term.Typ{g2} : Bk.Term}, +e_: {w == Bk.Term.Typ{c1} : Bk.Term}, j0: Ahead<ds, ks, n, g2, c1>) -> Ahead<ds, ks, n, u, w>:
  match j0:
    case Ahead{+c12, +p0, +r0}:
      Ahead{Bk.Term.Typ{c12}, MP.Step.typ{c1, c12, p0, e_, {==}}, W.U.typ{g2, c12, r0, eu, {==}}}

def fwd.typ(+ds: W.Defs(), +ks: W.Names(), +n: Nat, -u: Bk.Term, -w: Bk.Term, +g: Bk.Term, +g2: Bk.Term, +eu: {u == Bk.Term.Typ{g2} : Bk.Term}, vw: V.V1<(y => W.U<ds, ks, 1n+n, g, y>), (y => Bk.Term.Typ{y}), w>, i0: (@y: Bk.Term -> @z: W.U<ds, ks, 1n+n, g, y> -> Ahead<ds, ks, n, g2, y>)) -> Ahead<ds, ks, n, u, w>:
  match vw:
    case V.V1{+c1, q0, +e_}:
      fwd.typ.j(ds, ks, n, u, w, g, g2, c1, eu, e_, i0(c1, q0))

def fwd.min.j(+ds: W.Defs(), +ks: W.Names(), +n: Nat, -u: Bk.Term, -w: Bk.Term, +a: Bk.Term, +a2: Bk.Term, +b: Bk.Term, +b2: Bk.Term, +c1: Bk.Term, +c2: Bk.Term, +eu: {u == Bk.Term.Min{a2, b2} : Bk.Term}, +e_: {w == Bk.Term.Min{c1, c2} : Bk.Term}, j0: Ahead<ds, ks, n, a2, c1>, j1: Ahead<ds, ks, n, b2, c2>) -> Ahead<ds, ks, n, u, w>:
  match j0 j1:
    case Ahead{+c12, +p0, +r0} Ahead{+c22, +p1, +r1}:
      Ahead{Bk.Term.Min{c12, c22}, MP.Step.min{c1, c12, c2, c22, p0, p1, e_, {==}}, W.U.min{a2, c12, b2, c22, r0, r1, eu, {==}}}

def fwd.min(+ds: W.Defs(), +ks: W.Names(), +n: Nat, -u: Bk.Term, -w: Bk.Term, +a: Bk.Term, +a2: Bk.Term, +b: Bk.Term, +b2: Bk.Term, +eu: {u == Bk.Term.Min{a2, b2} : Bk.Term}, vw: V.V2<(y => W.U<ds, ks, 1n+n, a, y>), (z => W.U<ds, ks, 1n+n, b, z>), (y => z => Bk.Term.Min{y, z}), w>, i0: (@y: Bk.Term -> @z: W.U<ds, ks, 1n+n, a, y> -> Ahead<ds, ks, n, a2, y>), i1: (@y: Bk.Term -> @z: W.U<ds, ks, 1n+n, b, y> -> Ahead<ds, ks, n, b2, y>)) -> Ahead<ds, ks, n, u, w>:
  match vw:
    case V.V2{+c1, +c2, q0, q1, +e_}:
      fwd.min.j(ds, ks, n, u, w, a, a2, b, b2, c1, c2, eu, e_, i0(c1, q0), i1(c2, q1))

def fwd.all.j(+ds: W.Defs(), +ks: W.Names(), +n: Nat, -u: Bk.Term, -w: Bk.Term, +q: Bk.Quan, +A: Bk.Term, +A2: Bk.Term, +B: Bk.Term, +B2: Bk.Term, +c1: Bk.Term, +c2: Bk.Term, +eu: {u == Bk.Term.All{q, A2, B2} : Bk.Term}, +e_: {w == Bk.Term.All{q, c1, c2} : Bk.Term}, j0: Ahead<ds, ks, n, A2, c1>, j1: Ahead<ds, ks, n, B2, c2>) -> Ahead<ds, ks, n, u, w>:
  match j0 j1:
    case Ahead{+c12, +p0, +r0} Ahead{+c22, +p1, +r1}:
      Ahead{Bk.Term.All{q, c12, c22}, MP.Step.all{q, c1, c12, c2, c22, p0, p1, e_, {==}}, W.U.all{q, A2, c12, B2, c22, r0, r1, eu, {==}}}

def fwd.all(+ds: W.Defs(), +ks: W.Names(), +n: Nat, -u: Bk.Term, -w: Bk.Term, +q: Bk.Quan, +A: Bk.Term, +A2: Bk.Term, +B: Bk.Term, +B2: Bk.Term, +eu: {u == Bk.Term.All{q, A2, B2} : Bk.Term}, vw: V.V2<(y => W.U<ds, ks, 1n+n, A, y>), (z => W.U<ds, ks, 1n+n, B, z>), (y => z => Bk.Term.All{q, y, z}), w>, i0: (@y: Bk.Term -> @z: W.U<ds, ks, 1n+n, A, y> -> Ahead<ds, ks, n, A2, y>), i1: (@y: Bk.Term -> @z: W.U<ds, ks, 1n+n, B, y> -> Ahead<ds, ks, n, B2, y>)) -> Ahead<ds, ks, n, u, w>:
  match vw:
    case V.V2{+c1, +c2, q0, q1, +e_}:
      fwd.all.j(ds, ks, n, u, w, q, A, A2, B, B2, c1, c2, eu, e_, i0(c1, q0), i1(c2, q1))

def fwd.lam.j(+ds: W.Defs(), +ks: W.Names(), +n: Nat, -u: Bk.Term, -w: Bk.Term, +q: Bk.Quan, +p: Bk.Quan, +ep: {Th.Quan.lams_as(p, q) == True{} : Bool}, +f: Bk.Term, +f2: Bk.Term, +c1: Bk.Term, +eu: {u == Bk.Term.Lam{p, f2} : Bk.Term}, +e_: {w == Bk.Term.Lam{q, c1} : Bk.Term}, j0: Ahead<ds, ks, n, f2, c1>) -> Ahead<ds, ks, n, u, w>:
  match j0:
    case Ahead{+c12, +p0, +r0}:
      Ahead{Bk.Term.Lam{p, c12}, MP.Step.lam{q, p, c1, c12, p0, ep, e_, {==}}, W.U.lam{p, f2, c12, r0, eu, {==}}}

def fwd.lam(+ds: W.Defs(), +ks: W.Names(), +n: Nat, -u: Bk.Term, -w: Bk.Term, +q: Bk.Quan, +p: Bk.Quan, +ep: {Th.Quan.lams_as(p, q) == True{} : Bool}, +f: Bk.Term, +f2: Bk.Term, +eu: {u == Bk.Term.Lam{p, f2} : Bk.Term}, vw: V.V1<(y => W.U<ds, ks, 1n+n, f, y>), (y => Bk.Term.Lam{q, y}), w>, i0: (@y: Bk.Term -> @z: W.U<ds, ks, 1n+n, f, y> -> Ahead<ds, ks, n, f2, y>)) -> Ahead<ds, ks, n, u, w>:
  match vw:
    case V.V1{+c1, q0, +e_}:
      fwd.lam.j(ds, ks, n, u, w, q, p, ep, f, f2, c1, eu, e_, i0(c1, q0))

def fwd.app.j(+ds: W.Defs(), +ks: W.Names(), +n: Nat, -u: Bk.Term, -w: Bk.Term, +q: Bk.Quan, +f: Bk.Term, +f2: Bk.Term, +x: Bk.Term, +x2: Bk.Term, +c1: Bk.Term, +c2: Bk.Term, +eu: {u == Bk.Term.App{q, f2, x2} : Bk.Term}, +e_: {w == Bk.Term.App{q, c1, c2} : Bk.Term}, j0: Ahead<ds, ks, n, f2, c1>, j1: Ahead<ds, ks, n, x2, c2>) -> Ahead<ds, ks, n, u, w>:
  match j0 j1:
    case Ahead{+c12, +p0, +r0} Ahead{+c22, +p1, +r1}:
      Ahead{Bk.Term.App{q, c12, c22}, MP.Step.app{q, c1, c12, c2, c22, p0, p1, e_, {==}}, W.U.app{q, f2, c12, x2, c22, r0, r1, eu, {==}}}

def fwd.app(+ds: W.Defs(), +ks: W.Names(), +n: Nat, -u: Bk.Term, -w: Bk.Term, +q: Bk.Quan, +f: Bk.Term, +f2: Bk.Term, +x: Bk.Term, +x2: Bk.Term, +eu: {u == Bk.Term.App{q, f2, x2} : Bk.Term}, vw: V.V2<(y => W.U<ds, ks, 1n+n, f, y>), (z => W.U<ds, ks, 1n+n, x, z>), (y => z => Bk.Term.App{q, y, z}), w>, i0: (@y: Bk.Term -> @z: W.U<ds, ks, 1n+n, f, y> -> Ahead<ds, ks, n, f2, y>), i1: (@y: Bk.Term -> @z: W.U<ds, ks, 1n+n, x, y> -> Ahead<ds, ks, n, x2, y>)) -> Ahead<ds, ks, n, u, w>:
  match vw:
    case V.V2{+c1, +c2, q0, q1, +e_}:
      fwd.app.j(ds, ks, n, u, w, q, f, f2, x, x2, c1, c2, eu, e_, i0(c1, q0), i1(c2, q1))

def fwd.sig.j(+ds: W.Defs(), +ks: W.Names(), +n: Nat, -u: Bk.Term, -w: Bk.Term, +q: Bk.Quan, +A: Bk.Term, +A2: Bk.Term, +B: Bk.Term, +B2: Bk.Term, +c1: Bk.Term, +c2: Bk.Term, +eu: {u == Bk.Term.Sig{q, A2, B2} : Bk.Term}, +e_: {w == Bk.Term.Sig{q, c1, c2} : Bk.Term}, j0: Ahead<ds, ks, n, A2, c1>, j1: Ahead<ds, ks, n, B2, c2>) -> Ahead<ds, ks, n, u, w>:
  match j0 j1:
    case Ahead{+c12, +p0, +r0} Ahead{+c22, +p1, +r1}:
      Ahead{Bk.Term.Sig{q, c12, c22}, MP.Step.sig{q, c1, c12, c2, c22, p0, p1, e_, {==}}, W.U.sig{q, A2, c12, B2, c22, r0, r1, eu, {==}}}

def fwd.sig(+ds: W.Defs(), +ks: W.Names(), +n: Nat, -u: Bk.Term, -w: Bk.Term, +q: Bk.Quan, +A: Bk.Term, +A2: Bk.Term, +B: Bk.Term, +B2: Bk.Term, +eu: {u == Bk.Term.Sig{q, A2, B2} : Bk.Term}, vw: V.V2<(y => W.U<ds, ks, 1n+n, A, y>), (z => W.U<ds, ks, 1n+n, B, z>), (y => z => Bk.Term.Sig{q, y, z}), w>, i0: (@y: Bk.Term -> @z: W.U<ds, ks, 1n+n, A, y> -> Ahead<ds, ks, n, A2, y>), i1: (@y: Bk.Term -> @z: W.U<ds, ks, 1n+n, B, y> -> Ahead<ds, ks, n, B2, y>)) -> Ahead<ds, ks, n, u, w>:
  match vw:
    case V.V2{+c1, +c2, q0, q1, +e_}:
      fwd.sig.j(ds, ks, n, u, w, q, A, A2, B, B2, c1, c2, eu, e_, i0(c1, q0), i1(c2, q1))

def fwd.tup.j(+ds: W.Defs(), +ks: W.Names(), +n: Nat, -u: Bk.Term, -w: Bk.Term, +q: Bk.Quan, +a: Bk.Term, +a2: Bk.Term, +b: Bk.Term, +b2: Bk.Term, +c1: Bk.Term, +c2: Bk.Term, +eu: {u == Bk.Term.Tup{q, a2, b2} : Bk.Term}, +e_: {w == Bk.Term.Tup{q, c1, c2} : Bk.Term}, j0: Ahead<ds, ks, n, a2, c1>, j1: Ahead<ds, ks, n, b2, c2>) -> Ahead<ds, ks, n, u, w>:
  match j0 j1:
    case Ahead{+c12, +p0, +r0} Ahead{+c22, +p1, +r1}:
      Ahead{Bk.Term.Tup{q, c12, c22}, MP.Step.tup{q, c1, c12, c2, c22, p0, p1, e_, {==}}, W.U.tup{q, a2, c12, b2, c22, r0, r1, eu, {==}}}

def fwd.tup(+ds: W.Defs(), +ks: W.Names(), +n: Nat, -u: Bk.Term, -w: Bk.Term, +q: Bk.Quan, +a: Bk.Term, +a2: Bk.Term, +b: Bk.Term, +b2: Bk.Term, +eu: {u == Bk.Term.Tup{q, a2, b2} : Bk.Term}, vw: V.V2<(y => W.U<ds, ks, 1n+n, a, y>), (z => W.U<ds, ks, 1n+n, b, z>), (y => z => Bk.Term.Tup{q, y, z}), w>, i0: (@y: Bk.Term -> @z: W.U<ds, ks, 1n+n, a, y> -> Ahead<ds, ks, n, a2, y>), i1: (@y: Bk.Term -> @z: W.U<ds, ks, 1n+n, b, y> -> Ahead<ds, ks, n, b2, y>)) -> Ahead<ds, ks, n, u, w>:
  match vw:
    case V.V2{+c1, +c2, q0, q1, +e_}:
      fwd.tup.j(ds, ks, n, u, w, q, a, a2, b, b2, c1, c2, eu, e_, i0(c1, q0), i1(c2, q1))

def fwd.prj.j(+ds: W.Defs(), +ks: W.Names(), +n: Nat, -u: Bk.Term, -w: Bk.Term, +h: Bk.Term, +h2: Bk.Term, +c1: Bk.Term, +eu: {u == Bk.Term.Prj{h2} : Bk.Term}, +e_: {w == Bk.Term.Prj{c1} : Bk.Term}, j0: Ahead<ds, ks, n, h2, c1>) -> Ahead<ds, ks, n, u, w>:
  match j0:
    case Ahead{+c12, +p0, +r0}:
      Ahead{Bk.Term.Prj{c12}, MP.Step.prj{c1, c12, p0, e_, {==}}, W.U.prj{h2, c12, r0, eu, {==}}}

def fwd.prj(+ds: W.Defs(), +ks: W.Names(), +n: Nat, -u: Bk.Term, -w: Bk.Term, +h: Bk.Term, +h2: Bk.Term, +eu: {u == Bk.Term.Prj{h2} : Bk.Term}, vw: V.V1<(y => W.U<ds, ks, 1n+n, h, y>), (y => Bk.Term.Prj{y}), w>, i0: (@y: Bk.Term -> @z: W.U<ds, ks, 1n+n, h, y> -> Ahead<ds, ks, n, h2, y>)) -> Ahead<ds, ks, n, u, w>:
  match vw:
    case V.V1{+c1, q0, +e_}:
      fwd.prj.j(ds, ks, n, u, w, h, h2, c1, eu, e_, i0(c1, q0))

def fwd.mat.j(+ds: W.Defs(), +ks: W.Names(), +n: Nat, -u: Bk.Term, -w: Bk.Term, +k: W.Name(), +h: Bk.Term, +h2: Bk.Term, +m: Bk.Term, +m2: Bk.Term, +c1: Bk.Term, +c2: Bk.Term, +eu: {u == Bk.Term.Mat{k, h2, m2} : Bk.Term}, +e_: {w == Bk.Term.Mat{k, c1, c2} : Bk.Term}, j0: Ahead<ds, ks, n, h2, c1>, j1: Ahead<ds, ks, n, m2, c2>) -> Ahead<ds, ks, n, u, w>:
  match j0 j1:
    case Ahead{+c12, +p0, +r0} Ahead{+c22, +p1, +r1}:
      Ahead{Bk.Term.Mat{k, c12, c22}, MP.Step.mat{k, c1, c12, c2, c22, p0, p1, e_, {==}}, W.U.mat{k, h2, c12, m2, c22, r0, r1, eu, {==}}}

def fwd.mat(+ds: W.Defs(), +ks: W.Names(), +n: Nat, -u: Bk.Term, -w: Bk.Term, +k: W.Name(), +h: Bk.Term, +h2: Bk.Term, +m: Bk.Term, +m2: Bk.Term, +eu: {u == Bk.Term.Mat{k, h2, m2} : Bk.Term}, vw: V.V2<(y => W.U<ds, ks, 1n+n, h, y>), (z => W.U<ds, ks, 1n+n, m, z>), (y => z => Bk.Term.Mat{k, y, z}), w>, i0: (@y: Bk.Term -> @z: W.U<ds, ks, 1n+n, h, y> -> Ahead<ds, ks, n, h2, y>), i1: (@y: Bk.Term -> @z: W.U<ds, ks, 1n+n, m, y> -> Ahead<ds, ks, n, m2, y>)) -> Ahead<ds, ks, n, u, w>:
  match vw:
    case V.V2{+c1, +c2, q0, q1, +e_}:
      fwd.mat.j(ds, ks, n, u, w, k, h, h2, m, m2, c1, c2, eu, e_, i0(c1, q0), i1(c2, q1))

def fwd.eql.j(+ds: W.Defs(), +ks: W.Names(), +n: Nat, -u: Bk.Term, -w: Bk.Term, +a: Bk.Term, +a2: Bk.Term, +b: Bk.Term, +b2: Bk.Term, +T: Bk.Term, +T2: Bk.Term, +c1: Bk.Term, +c2: Bk.Term, +c3: Bk.Term, +eu: {u == Bk.Term.Eql{a2, b2, T2} : Bk.Term}, +e_: {w == Bk.Term.Eql{c1, c2, c3} : Bk.Term}, j0: Ahead<ds, ks, n, a2, c1>, j1: Ahead<ds, ks, n, b2, c2>, j2: Ahead<ds, ks, n, T2, c3>) -> Ahead<ds, ks, n, u, w>:
  match j0 j1 j2:
    case Ahead{+c12, +p0, +r0} Ahead{+c22, +p1, +r1} Ahead{+c32, +p2, +r2}:
      Ahead{Bk.Term.Eql{c12, c22, c32}, MP.Step.eql{c1, c12, c2, c22, c3, c32, p0, p1, p2, e_, {==}}, W.U.eql{a2, c12, b2, c22, T2, c32, r0, r1, r2, eu, {==}}}

def fwd.eql(+ds: W.Defs(), +ks: W.Names(), +n: Nat, -u: Bk.Term, -w: Bk.Term, +a: Bk.Term, +a2: Bk.Term, +b: Bk.Term, +b2: Bk.Term, +T: Bk.Term, +T2: Bk.Term, +eu: {u == Bk.Term.Eql{a2, b2, T2} : Bk.Term}, vw: V.V3<(y => W.U<ds, ks, 1n+n, a, y>), (z => W.U<ds, ks, 1n+n, b, z>), (o => W.U<ds, ks, 1n+n, T, o>), (y => z => o => Bk.Term.Eql{y, z, o}), w>, i0: (@y: Bk.Term -> @z: W.U<ds, ks, 1n+n, a, y> -> Ahead<ds, ks, n, a2, y>), i1: (@y: Bk.Term -> @z: W.U<ds, ks, 1n+n, b, y> -> Ahead<ds, ks, n, b2, y>), i2: (@y: Bk.Term -> @z: W.U<ds, ks, 1n+n, T, y> -> Ahead<ds, ks, n, T2, y>)) -> Ahead<ds, ks, n, u, w>:
  match vw:
    case V.V3{+c1, +c2, +c3, q0, q1, q2, +e_}:
      fwd.eql.j(ds, ks, n, u, w, a, a2, b, b2, T, T2, c1, c2, c3, eu, e_, i0(c1, q0), i1(c2, q1), i2(c3, q2))

def fwd.rwt.j(+ds: W.Defs(), +ks: W.Names(), +n: Nat, -u: Bk.Term, -w: Bk.Term, +e: Bk.Term, +e2: Bk.Term, +P: Bk.Term, +P2: Bk.Term, +f: Bk.Term, +f2: Bk.Term, +c1: Bk.Term, +c2: Bk.Term, +c3: Bk.Term, +eu: {u == Bk.Term.Rwt{e2, P2, f2} : Bk.Term}, +e_: {w == Bk.Term.Rwt{c1, c2, c3} : Bk.Term}, j0: Ahead<ds, ks, n, e2, c1>, j1: Ahead<ds, ks, n, P2, c2>, j2: Ahead<ds, ks, n, f2, c3>) -> Ahead<ds, ks, n, u, w>:
  match j0 j1 j2:
    case Ahead{+c12, +p0, +r0} Ahead{+c22, +p1, +r1} Ahead{+c32, +p2, +r2}:
      Ahead{Bk.Term.Rwt{c12, c22, c32}, MP.Step.rwt{c1, c12, c2, c22, c3, c32, p0, p1, p2, e_, {==}}, W.U.rwt{e2, c12, P2, c22, f2, c32, r0, r1, r2, eu, {==}}}

def fwd.rwt(+ds: W.Defs(), +ks: W.Names(), +n: Nat, -u: Bk.Term, -w: Bk.Term, +e: Bk.Term, +e2: Bk.Term, +P: Bk.Term, +P2: Bk.Term, +f: Bk.Term, +f2: Bk.Term, +eu: {u == Bk.Term.Rwt{e2, P2, f2} : Bk.Term}, vw: V.V3<(y => W.U<ds, ks, 1n+n, e, y>), (z => W.U<ds, ks, 1n+n, P, z>), (o => W.U<ds, ks, 1n+n, f, o>), (y => z => o => Bk.Term.Rwt{y, z, o}), w>, i0: (@y: Bk.Term -> @z: W.U<ds, ks, 1n+n, e, y> -> Ahead<ds, ks, n, e2, y>), i1: (@y: Bk.Term -> @z: W.U<ds, ks, 1n+n, P, y> -> Ahead<ds, ks, n, P2, y>), i2: (@y: Bk.Term -> @z: W.U<ds, ks, 1n+n, f, y> -> Ahead<ds, ks, n, f2, y>)) -> Ahead<ds, ks, n, u, w>:
  match vw:
    case V.V3{+c1, +c2, +c3, q0, q1, q2, +e_}:
      fwd.rwt.j(ds, ks, n, u, w, e, e2, P, P2, f, f2, c1, c2, c3, eu, e_, i0(c1, q0), i1(c2, q1), i2(c3, q2))

def fwd.unlet.j(+ds: W.Defs(), +ks: W.Names(), +n: Nat, -u: Bk.Term, -w: Bk.Term, +q: Bk.Quan, +v: Bk.Term, +v2: Bk.Term, +f: Bk.Term, +f2: Bk.Term, +c1: Bk.Term, +c2: Bk.Term, +eu: {u == Ev.Term.inst(f2, v2) : Bk.Term}, +e_: {w == Bk.Term.Let{q, c1, c2} : Bk.Term}, j0: Ahead<ds, ks, n, v2, c1>, j1: Ahead<ds, ks, n, f2, c2>) -> Ahead<ds, ks, n, u, w>:
  match j0 j1:
    case Ahead{+c12, +p0, +r0} Ahead{+c22, +p1, +r1}:
      Ahead{Ev.Term.inst(c22, c12), MP.Step.unlet{q, c1, c12, c2, c22, p0, p1, e_, {==}}, (%Equal.sym(Bk.Term, u, Ev.Term.inst(f2, v2), eu) : W.U<ds, ks, n, _, Ev.Term.inst(c22, c12)>; W.insts(ds, ks, n, f2, c22, v2, c12, r1, r0))}

def fwd.unlet(+ds: W.Defs(), +ks: W.Names(), +n: Nat, -u: Bk.Term, -w: Bk.Term, +q: Bk.Quan, +v: Bk.Term, +v2: Bk.Term, +f: Bk.Term, +f2: Bk.Term, +eu: {u == Ev.Term.inst(f2, v2) : Bk.Term}, vw: V.V2<(y => W.U<ds, ks, 1n+n, v, y>), (z => W.U<ds, ks, 1n+n, f, z>), (y => z => Bk.Term.Let{q, y, z}), w>, i0: (@y: Bk.Term -> @z: W.U<ds, ks, 1n+n, v, y> -> Ahead<ds, ks, n, v2, y>), i1: (@y: Bk.Term -> @z: W.U<ds, ks, 1n+n, f, y> -> Ahead<ds, ks, n, f2, y>)) -> Ahead<ds, ks, n, u, w>:
  match vw:
    case V.V2{+c1, +c2, q0, q1, +e_}:
      fwd.unlet.j(ds, ks, n, u, w, q, v, v2, f, f2, c1, c2, eu, e_, i0(c1, q0), i1(c2, q1))

type Meet<-ds: W.Defs(), -ks: W.Names(), -n: Nat, -u: Bk.Term, -a: Bk.Term, -b: Bk.Term> is Data:
  Meet.min{r: W.U<ds, ks, n, u, Bk.Term.Min{a, b}>}
  Meet.meet{c: Bk.Term, e: {c == Th.Term.qmin(a, b) : Bk.Term}, r: W.U<ds, ks, n, u, c>}

def lab(+ds: W.Defs(), +ks: W.Names(), +n: Nat, -a: Bk.Term, -w: Bk.Term, +k: W.Name(), ea: {Bk.Term.Lab{k} == a : Bk.Term}, r: W.U<ds, ks, n, a, w>) -> {w == Bk.Term.Lab{k} : Bk.Term}:
  V.view(ds, ks, n, Bk.Term.Lab{k}, w, (%Equal.sym(Bk.Term, Bk.Term.Lab{k}, a, ea) : W.U<ds, ks, n, _, w>; r))

def meets(+ds: W.Defs(), +ks: W.Names(), +n: Nat, +a: Bk.Term, +b: Bk.Term, +a2: Bk.Term, +b2: Bk.Term, +ra: W.U<ds, ks, n, a, a2>, +rb: W.U<ds, ks, n, b, b2>, v: MP.QV<a, b>) -> Meet<ds, ks, n, Th.Term.qmin(a, b), a2, b2>:
  match v:
    case MP.QV.l2{+ea}:
      Meet.meet{b2, (%Equal.sym(Bk.Term, a2, Th.Term.quan(Bk.Quan.Q2{}), lab(ds, ks, n, a, a2, Ev.Quan.name(Bk.Quan.Q2{}), ea, ra)) : {b2 == Th.Term.qmin(_, b2) : Bk.Term}; {==}),
        (%ea : W.U<ds, ks, n, Th.Term.qmin(_, b), b2>; rb)}
    case MP.QV.r2{+eb}:
      Meet.meet{a2, (%Equal.sym(Bk.Term, b2, Th.Term.quan(Bk.Quan.Q2{}), lab(ds, ks, n, b, b2, Ev.Quan.name(Bk.Quan.Q2{}), eb, rb)) : {a2 == Th.Term.qmin(a2, _) : Bk.Term}; MP.qmin_r2(a2)),
        (%eb : W.U<ds, ks, n, Th.Term.qmin(a, _), a2>; %MP.qmin_r2(a) : W.U<ds, ks, n, _, a2>; ra)}
    case MP.QV.l0{+ea}:
      Meet.meet{Th.Term.quan(Bk.Quan.Q0{}), (%Equal.sym(Bk.Term, a2, Th.Term.quan(Bk.Quan.Q0{}), lab(ds, ks, n, a, a2, Ev.Quan.name(Bk.Quan.Q0{}), ea, ra)) : {Th.Term.quan(Bk.Quan.Q0{}) == Th.Term.qmin(_, b2) : Bk.Term}; MP.qmin_l0(b2)),
        (%ea : W.U<ds, ks, n, Th.Term.qmin(_, b), Th.Term.quan(Bk.Quan.Q0{})>; %MP.qmin_l0(b) : W.U<ds, ks, n, _, Th.Term.quan(Bk.Quan.Q0{})>; W.U.lab{Ev.Quan.name(Bk.Quan.Q0{}), {==}, {==}})}
    case MP.QV.r0{+eb}:
      Meet.meet{Th.Term.quan(Bk.Quan.Q0{}), (%Equal.sym(Bk.Term, b2, Th.Term.quan(Bk.Quan.Q0{}), lab(ds, ks, n, b, b2, Ev.Quan.name(Bk.Quan.Q0{}), eb, rb)) : {Th.Term.quan(Bk.Quan.Q0{}) == Th.Term.qmin(a2, _) : Bk.Term}; MP.qmin_r0(a2)),
        (%eb : W.U<ds, ks, n, Th.Term.qmin(a, _), Th.Term.quan(Bk.Quan.Q0{})>; %MP.qmin_r0(a) : W.U<ds, ks, n, _, Th.Term.quan(Bk.Quan.Q0{})>; W.U.lab{Ev.Quan.name(Bk.Quan.Q0{}), {==}, {==}})}
    case MP.QV.b1{+ea, +eb}:
      Meet.meet{Th.Term.quan(Bk.Quan.Q1{}), (%Equal.sym(Bk.Term, a2, Th.Term.quan(Bk.Quan.Q1{}), lab(ds, ks, n, a, a2, Ev.Quan.name(Bk.Quan.Q1{}), ea, ra)) : {Th.Term.quan(Bk.Quan.Q1{}) == Th.Term.qmin(_, b2) : Bk.Term}; %Equal.sym(Bk.Term, b2, Th.Term.quan(Bk.Quan.Q1{}), lab(ds, ks, n, b, b2, Ev.Quan.name(Bk.Quan.Q1{}), eb, rb)) : {Th.Term.quan(Bk.Quan.Q1{}) == Th.Term.qmin(Th.Term.quan(Bk.Quan.Q1{}), _) : Bk.Term}; {==}),
        (%ea : W.U<ds, ks, n, Th.Term.qmin(_, b), Th.Term.quan(Bk.Quan.Q1{})>; %eb : W.U<ds, ks, n, Th.Term.qmin(Th.Term.quan(Bk.Quan.Q1{}), _), Th.Term.quan(Bk.Quan.Q1{})>; W.U.lab{Ev.Quan.name(Bk.Quan.Q1{}), {==}, {==}})}
    case MP.QV.min{+e}:
      Meet.min{(%e : W.U<ds, ks, n, _, Bk.Term.Min{a2, b2}>; W.U.min{a, a2, b, b2, ra, rb, {==}, {==}})}

def fwd.meet.m(-ds: W.Defs(), -ks: W.Names(), -n: Nat, -u: Bk.Term, -w: Bk.Term, -m: Bk.Term, +a: Bk.Term, +b: Bk.Term, +a2: Bk.Term, +b2: Bk.Term, eu: {u == m : Bk.Term}, e: {w == Bk.Term.Min{a, b} : Bk.Term},
  pa: MP.Step<D.Defs.keep(ds, ks), a, a2>, pb: MP.Step<D.Defs.keep(ds, ks), b, b2>, g: Meet<ds, ks, n, m, a2, b2>) -> Ahead<ds, ks, n, u, w>:
  match g:
    case Meet.min{r}:
      Ahead{Bk.Term.Min{a2, b2}, MP.Step.min{a, a2, b, b2, pa, pb, e, {==}}, (%Equal.sym(Bk.Term, u, m, eu) : W.U<ds, ks, n, _, Bk.Term.Min{a2, b2}>; r)}
    case Meet.meet{+c, ec, r}:
      Ahead{c, MP.Step.meet{a, a2, b, b2, pa, pb, e, ec}, (%Equal.sym(Bk.Term, u, m, eu) : W.U<ds, ks, n, _, c>; r)}

def fwd.meet.j(+ds: W.Defs(), +ks: W.Names(), +n: Nat, -u: Bk.Term, -w: Bk.Term, +a: Bk.Term, +a2: Bk.Term, +b: Bk.Term, +b2: Bk.Term, +c1: Bk.Term, +c2: Bk.Term, +eu: {u == Th.Term.qmin(a2, b2) : Bk.Term}, +e_: {w == Bk.Term.Min{c1, c2} : Bk.Term}, j0: Ahead<ds, ks, n, a2, c1>, j1: Ahead<ds, ks, n, b2, c2>) -> Ahead<ds, ks, n, u, w>:
  match j0 j1:
    case Ahead{+c12, +p0, +r0} Ahead{+c22, +p1, +r1}:
      fwd.meet.m(ds, ks, n, u, w, Th.Term.qmin(a2, b2), c1, c2, c12, c22, eu, e_, p0, p1, meets(ds, ks, n, a2, b2, c12, c22, r0, r1, MP.QV.of(a2, b2)))

def fwd.meet(+ds: W.Defs(), +ks: W.Names(), +n: Nat, -u: Bk.Term, -w: Bk.Term, +a: Bk.Term, +a2: Bk.Term, +b: Bk.Term, +b2: Bk.Term, +eu: {u == Th.Term.qmin(a2, b2) : Bk.Term}, vw: V.V2<(y => W.U<ds, ks, 1n+n, a, y>), (z => W.U<ds, ks, 1n+n, b, z>), (y => z => Bk.Term.Min{y, z}), w>, i0: (@y: Bk.Term -> @z: W.U<ds, ks, 1n+n, a, y> -> Ahead<ds, ks, n, a2, y>), i1: (@y: Bk.Term -> @z: W.U<ds, ks, 1n+n, b, y> -> Ahead<ds, ks, n, b2, y>)) -> Ahead<ds, ks, n, u, w>:
  match vw:
    case V.V2{+c1, +c2, q0, q1, +e_}:
      fwd.meet.j(ds, ks, n, u, w, a, a2, b, b2, c1, c2, eu, e_, i0(c1, q0), i1(c2, q1))

