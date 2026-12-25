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
import ./meta_fits.bend as MF
import ./par.bend as P
import ./weak_rel.bend as W
import ./weak_hide.bend as Hi
import ./weak_view.bend as V
import ./weak_node.bend as N

# A step in the book is a step in the part: the rules that reduce, and all rules
# ==============================================================================

def fwd.unann.j(+ds: W.Defs(), +ks: W.Names(), +n: Nat, -u: Bk.Term, -w: Bk.Term, +c1: Bk.Term, +c2: Bk.Term, +e_: {w == Bk.Term.Ann{c1, c2} : Bk.Term}, h: N.Ahead<ds, ks, n, u, c1>) -> N.Ahead<ds, ks, n, u, w>:
  match h:
    case N.Ahead{+d, p, r}:
      N.Ahead{d, MP.Step.unann{c1, c2, p, e_}, r}

def fwd.unann(+ds: W.Defs(), +ks: W.Names(), +n: Nat, -u: Bk.Term, -w: Bk.Term, +x: Bk.Term, +T: Bk.Term, vw: V.V2<(y => W.U<ds, ks, 1n+n, x, y>), (z => W.U<ds, ks, 1n+n, T, z>), (y => z => Bk.Term.Ann{y, z}), w>, i0: (@y: Bk.Term -> @z: W.U<ds, ks, 1n+n, x, y> -> N.Ahead<ds, ks, n, u, y>)) -> N.Ahead<ds, ks, n, u, w>:
  match vw:
    case V.V2{+c1, +c2, q0, q1, +e_}:
      fwd.unann.j(ds, ks, n, u, w, c1, c2, e_, i0(c1, q0))

def fwd.beta.j(+ds: W.Defs(), +ks: W.Names(), +n: Nat, -u: Bk.Term, -w: Bk.Term, +q: Bk.Quan, +p: Bk.Quan, +f: Bk.Term, +f2: Bk.Term, +x: Bk.Term, +x2: Bk.Term, +eu: {u == Ev.Term.inst(f2, x2) : Bk.Term}, +c1: Bk.Term, +c2: Bk.Term, +e_: {w == Bk.Term.App{q, c1, c2} : Bk.Term}, +g: Bk.Term, +e1: {c1 == Bk.Term.Lam{p, g} : Bk.Term}, j0: N.Ahead<ds, ks, n, f2, g>, j1: N.Ahead<ds, ks, n, x2, c2>) -> N.Ahead<ds, ks, n, u, w>:
  match j0 j1:
    case N.Ahead{+g2, +p0, +r0} N.Ahead{+d2, +p1, +r1}:
      N.Ahead{Ev.Term.inst(g2, d2), MP.Step.beta{q, p, g, g2, c2, d2, p0, p1, Equal.trans(Bk.Term, w, Bk.Term.App{q, c1, c2}, Bk.Term.App{q, Bk.Term.Lam{p, g}, c2}, e_, Equal.cong(Bk.Term, Bk.Term, s => Bk.Term.App{q, s, c2}, c1, Bk.Term.Lam{p, g}, e1)), {==}}, (%Equal.sym(Bk.Term, u, Ev.Term.inst(f2, x2), eu) : W.U<ds, ks, n, _, Ev.Term.inst(g2, d2)>; W.insts(ds, ks, n, f2, g2, x2, d2, r0, r1))}

def fwd.beta.l(+ds: W.Defs(), +ks: W.Names(), +n: Nat, -u: Bk.Term, -w: Bk.Term, +q: Bk.Quan, +p: Bk.Quan, +f: Bk.Term, +f2: Bk.Term, +x: Bk.Term, +x2: Bk.Term, +eu: {u == Ev.Term.inst(f2, x2) : Bk.Term}, +c1: Bk.Term, +c2: Bk.Term, +e_: {w == Bk.Term.App{q, c1, c2} : Bk.Term}, vw: V.V1<(y => W.U<ds, ks, 1n+n, f, y>), (y => Bk.Term.Lam{p, y}), c1>, i0: (@y: Bk.Term -> @z: W.U<ds, ks, 1n+n, f, y> -> N.Ahead<ds, ks, n, f2, y>), j1: N.Ahead<ds, ks, n, x2, c2>) -> N.Ahead<ds, ks, n, u, w>:
  match vw:
    case V.V1{+g, q0, +e1}:
      fwd.beta.j(ds, ks, n, u, w, q, p, f, f2, x, x2, eu, c1, c2, e_, g, e1, i0(g, q0), j1)

def fwd.beta(+ds: W.Defs(), +ks: W.Names(), +n: Nat, -u: Bk.Term, -w: Bk.Term, +q: Bk.Quan, +p: Bk.Quan, +f: Bk.Term, +f2: Bk.Term, +x: Bk.Term, +x2: Bk.Term, +eu: {u == Ev.Term.inst(f2, x2) : Bk.Term}, vw: V.V2<(y => W.U<ds, ks, 1n+n, Bk.Term.Lam{p, f}, y>), (z => W.U<ds, ks, 1n+n, x, z>), (y => z => Bk.Term.App{q, y, z}), w>, i0: (@y: Bk.Term -> @z: W.U<ds, ks, 1n+n, f, y> -> N.Ahead<ds, ks, n, f2, y>), i1: (@y: Bk.Term -> @z: W.U<ds, ks, 1n+n, x, y> -> N.Ahead<ds, ks, n, x2, y>)) -> N.Ahead<ds, ks, n, u, w>:
  match vw:
    case V.V2{+c1, +c2, q0, q1, +e_}:
      fwd.beta.l(ds, ks, n, u, w, q, p, f, f2, x, x2, eu, c1, c2, e_, V.view(ds, ks, 1n+n, Bk.Term.Lam{p, f}, c1, q0), i0, i1(c2, q1))

def fwd.split.j(+ds: W.Defs(), +ks: W.Names(), +n: Nat, -u: Bk.Term, -w: Bk.Term, +q: Bk.Quan, +r: Bk.Quan, +h: Bk.Term, +h2: Bk.Term, +a: Bk.Term, +a2: Bk.Term, +b: Bk.Term, +b2: Bk.Term, +eu: {u == Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(r, q), h2, a2}, b2} : Bk.Term}, +c1: Bk.Term, +c2: Bk.Term, +e_: {w == Bk.Term.App{q, c1, c2} : Bk.Term}, +g: Bk.Term, +k: Bk.Term, +l: Bk.Term, +e1: {c1 == Bk.Term.Prj{g} : Bk.Term}, +e2: {c2 == Bk.Term.Tup{r, k, l} : Bk.Term}, j0: N.Ahead<ds, ks, n, h2, g>, j1: N.Ahead<ds, ks, n, a2, k>, j2: N.Ahead<ds, ks, n, b2, l>) -> N.Ahead<ds, ks, n, u, w>:
  match j0 j1 j2:
    case N.Ahead{+g2, +p0, +r0} N.Ahead{+k2, +p1, +r1} N.Ahead{+l2, +p2, +r2}:
      N.Ahead{Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(r, q), g2, k2}, l2}, MP.Step.split{q, r, g, g2, k, k2, l, l2, p0, p1, p2, Equal.trans(Bk.Term, w, Bk.Term.App{q, Bk.Term.Prj{g}, c2}, Bk.Term.App{q, Bk.Term.Prj{g}, Bk.Term.Tup{r, k, l}}, Equal.trans(Bk.Term, w, Bk.Term.App{q, c1, c2}, Bk.Term.App{q, Bk.Term.Prj{g}, c2}, e_, Equal.cong(Bk.Term, Bk.Term, s => Bk.Term.App{q, s, c2}, c1, Bk.Term.Prj{g}, e1)), Equal.cong(Bk.Term, Bk.Term, s => Bk.Term.App{q, Bk.Term.Prj{g}, s}, c2, Bk.Term.Tup{r, k, l}, e2)), {==}},
        W.U.app{q, Bk.Term.App{Ev.Quan.fld(r, q), h2, a2}, Bk.Term.App{Ev.Quan.fld(r, q), g2, k2}, b2, l2, W.U.app{Ev.Quan.fld(r, q), h2, g2, a2, k2, r0, r1, {==}, {==}}, r2, eu, {==}}}

def fwd.split.l(+ds: W.Defs(), +ks: W.Names(), +n: Nat, -u: Bk.Term, -w: Bk.Term, +q: Bk.Quan, +r: Bk.Quan, +h: Bk.Term, +h2: Bk.Term, +a: Bk.Term, +a2: Bk.Term, +b: Bk.Term, +b2: Bk.Term, +eu: {u == Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(r, q), h2, a2}, b2} : Bk.Term}, +c1: Bk.Term, +c2: Bk.Term, +e_: {w == Bk.Term.App{q, c1, c2} : Bk.Term}, vw: V.V1<(y => W.U<ds, ks, 1n+n, h, y>), (y => Bk.Term.Prj{y}), c1>, vz: V.V2<(y => W.U<ds, ks, 1n+n, a, y>), (z => W.U<ds, ks, 1n+n, b, z>), (y => z => Bk.Term.Tup{r, y, z}), c2>, i0: (@y: Bk.Term -> @z: W.U<ds, ks, 1n+n, h, y> -> N.Ahead<ds, ks, n, h2, y>), i1: (@y: Bk.Term -> @z: W.U<ds, ks, 1n+n, a, y> -> N.Ahead<ds, ks, n, a2, y>), i2: (@y: Bk.Term -> @z: W.U<ds, ks, 1n+n, b, y> -> N.Ahead<ds, ks, n, b2, y>)) -> N.Ahead<ds, ks, n, u, w>:
  match vw vz:
    case V.V1{+g, q0, +e1} V.V2{+k, +l, q1, q2, +e2}:
      fwd.split.j(ds, ks, n, u, w, q, r, h, h2, a, a2, b, b2, eu, c1, c2, e_, g, k, l, e1, e2, i0(g, q0), i1(k, q1), i2(l, q2))

def fwd.split(+ds: W.Defs(), +ks: W.Names(), +n: Nat, -u: Bk.Term, -w: Bk.Term, +q: Bk.Quan, +r: Bk.Quan, +h: Bk.Term, +h2: Bk.Term, +a: Bk.Term, +a2: Bk.Term, +b: Bk.Term, +b2: Bk.Term, +eu: {u == Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(r, q), h2, a2}, b2} : Bk.Term}, vw: V.V2<(y => W.U<ds, ks, 1n+n, Bk.Term.Prj{h}, y>), (z => W.U<ds, ks, 1n+n, Bk.Term.Tup{r, a, b}, z>), (y => z => Bk.Term.App{q, y, z}), w>, i0: (@y: Bk.Term -> @z: W.U<ds, ks, 1n+n, h, y> -> N.Ahead<ds, ks, n, h2, y>), i1: (@y: Bk.Term -> @z: W.U<ds, ks, 1n+n, a, y> -> N.Ahead<ds, ks, n, a2, y>), i2: (@y: Bk.Term -> @z: W.U<ds, ks, 1n+n, b, y> -> N.Ahead<ds, ks, n, b2, y>)) -> N.Ahead<ds, ks, n, u, w>:
  match vw:
    case V.V2{+c1, +c2, q0, q1, +e_}:
      fwd.split.l(ds, ks, n, u, w, q, r, h, h2, a, a2, b, b2, eu, c1, c2, e_, V.view(ds, ks, 1n+n, Bk.Term.Prj{h}, c1, q0), V.view(ds, ks, 1n+n, Bk.Term.Tup{r, a, b}, c2, q1), i0, i1, i2)

def fwd.hit.j(+ds: W.Defs(), +ks: W.Names(), +n: Nat, -u: Bk.Term, -w: Bk.Term, +q: Bk.Quan, +k: W.Name(), +h: Bk.Term, +m: Bk.Term, +c1: Bk.Term, +c2: Bk.Term, +e_: {w == Bk.Term.App{q, c1, c2} : Bk.Term}, +g: Bk.Term, +l: Bk.Term, +e1: {c1 == Bk.Term.Mat{k, g, l} : Bk.Term}, +e2: {c2 == Bk.Term.Lab{k} : Bk.Term}, j0: N.Ahead<ds, ks, n, u, g>) -> N.Ahead<ds, ks, n, u, w>:
  match j0:
    case N.Ahead{+g2, +p0, +r0}:
      N.Ahead{g2, MP.Step.hit{q, k, g, l, p0, Equal.trans(Bk.Term, w, Bk.Term.App{q, Bk.Term.Mat{k, g, l}, c2}, Bk.Term.App{q, Bk.Term.Mat{k, g, l}, Bk.Term.Lab{k}}, Equal.trans(Bk.Term, w, Bk.Term.App{q, c1, c2}, Bk.Term.App{q, Bk.Term.Mat{k, g, l}, c2}, e_, Equal.cong(Bk.Term, Bk.Term, s => Bk.Term.App{q, s, c2}, c1, Bk.Term.Mat{k, g, l}, e1)), Equal.cong(Bk.Term, Bk.Term, s => Bk.Term.App{q, Bk.Term.Mat{k, g, l}, s}, c2, Bk.Term.Lab{k}, e2))}, r0}

def fwd.hit.l(+ds: W.Defs(), +ks: W.Names(), +n: Nat, -u: Bk.Term, -w: Bk.Term, +q: Bk.Quan, +k: W.Name(), +h: Bk.Term, +m: Bk.Term, +c1: Bk.Term, +c2: Bk.Term, +e_: {w == Bk.Term.App{q, c1, c2} : Bk.Term}, vw: V.V2<(y => W.U<ds, ks, 1n+n, h, y>), (z => W.U<ds, ks, 1n+n, m, z>), (y => z => Bk.Term.Mat{k, y, z}), c1>, +e2: {c2 == Bk.Term.Lab{k} : Bk.Term}, i0: (@y: Bk.Term -> @z: W.U<ds, ks, 1n+n, h, y> -> N.Ahead<ds, ks, n, u, y>)) -> N.Ahead<ds, ks, n, u, w>:
  match vw:
    case V.V2{+g, +l, q0, q1, +e1}:
      fwd.hit.j(ds, ks, n, u, w, q, k, h, m, c1, c2, e_, g, l, e1, e2, i0(g, q0))

def fwd.hit(+ds: W.Defs(), +ks: W.Names(), +n: Nat, -u: Bk.Term, -w: Bk.Term, +q: Bk.Quan, +k: W.Name(), +h: Bk.Term, +m: Bk.Term, vw: V.V2<(y => W.U<ds, ks, 1n+n, Bk.Term.Mat{k, h, m}, y>), (z => W.U<ds, ks, 1n+n, Bk.Term.Lab{k}, z>), (y => z => Bk.Term.App{q, y, z}), w>, i0: (@y: Bk.Term -> @z: W.U<ds, ks, 1n+n, h, y> -> N.Ahead<ds, ks, n, u, y>)) -> N.Ahead<ds, ks, n, u, w>:
  match vw:
    case V.V2{+c1, +c2, q0, q1, +e_}:
      fwd.hit.l(ds, ks, n, u, w, q, k, h, m, c1, c2, e_, V.view(ds, ks, 1n+n, Bk.Term.Mat{k, h, m}, c1, q0), V.view(ds, ks, 1n+n, Bk.Term.Lab{k}, c2, q1), i0)

def fwd.miss.j(+ds: W.Defs(), +ks: W.Names(), +n: Nat, -u: Bk.Term, -w: Bk.Term, +q: Bk.Quan, +j: W.Name(), +k: W.Name(), +h: Bk.Term, +m: Bk.Term, +m2: Bk.Term, +ne: {Sd.Name.is_eq(j, k) == False{} : Bool}, +eu: {u == Bk.Term.App{q, m2, Bk.Term.Lab{j}} : Bk.Term}, +c1: Bk.Term, +c2: Bk.Term, +e_: {w == Bk.Term.App{q, c1, c2} : Bk.Term}, +g: Bk.Term, +l: Bk.Term, +e1: {c1 == Bk.Term.Mat{k, g, l} : Bk.Term}, +e2: {c2 == Bk.Term.Lab{j} : Bk.Term}, j0: N.Ahead<ds, ks, n, m2, l>) -> N.Ahead<ds, ks, n, u, w>:
  match j0:
    case N.Ahead{+l2, +p0, +r0}:
      N.Ahead{Bk.Term.App{q, l2, Bk.Term.Lab{j}}, MP.Step.miss{q, j, k, g, l, l2, p0, ne, Equal.trans(Bk.Term, w, Bk.Term.App{q, Bk.Term.Mat{k, g, l}, c2}, Bk.Term.App{q, Bk.Term.Mat{k, g, l}, Bk.Term.Lab{j}}, Equal.trans(Bk.Term, w, Bk.Term.App{q, c1, c2}, Bk.Term.App{q, Bk.Term.Mat{k, g, l}, c2}, e_, Equal.cong(Bk.Term, Bk.Term, s => Bk.Term.App{q, s, c2}, c1, Bk.Term.Mat{k, g, l}, e1)), Equal.cong(Bk.Term, Bk.Term, s => Bk.Term.App{q, Bk.Term.Mat{k, g, l}, s}, c2, Bk.Term.Lab{j}, e2)), {==}}, W.U.app{q, m2, l2, Bk.Term.Lab{j}, Bk.Term.Lab{j}, r0, W.U.lab{j, {==}, {==}}, eu, {==}}}

def fwd.miss.l(+ds: W.Defs(), +ks: W.Names(), +n: Nat, -u: Bk.Term, -w: Bk.Term, +q: Bk.Quan, +j: W.Name(), +k: W.Name(), +h: Bk.Term, +m: Bk.Term, +m2: Bk.Term, +ne: {Sd.Name.is_eq(j, k) == False{} : Bool}, +eu: {u == Bk.Term.App{q, m2, Bk.Term.Lab{j}} : Bk.Term}, +c1: Bk.Term, +c2: Bk.Term, +e_: {w == Bk.Term.App{q, c1, c2} : Bk.Term}, vw: V.V2<(y => W.U<ds, ks, 1n+n, h, y>), (z => W.U<ds, ks, 1n+n, m, z>), (y => z => Bk.Term.Mat{k, y, z}), c1>, +e2: {c2 == Bk.Term.Lab{j} : Bk.Term}, i0: (@y: Bk.Term -> @z: W.U<ds, ks, 1n+n, m, y> -> N.Ahead<ds, ks, n, m2, y>)) -> N.Ahead<ds, ks, n, u, w>:
  match vw:
    case V.V2{+g, +l, q0, q1, +e1}:
      fwd.miss.j(ds, ks, n, u, w, q, j, k, h, m, m2, ne, eu, c1, c2, e_, g, l, e1, e2, i0(l, q1))

def fwd.miss(+ds: W.Defs(), +ks: W.Names(), +n: Nat, -u: Bk.Term, -w: Bk.Term, +q: Bk.Quan, +j: W.Name(), +k: W.Name(), +h: Bk.Term, +m: Bk.Term, +m2: Bk.Term, +ne: {Sd.Name.is_eq(j, k) == False{} : Bool}, +eu: {u == Bk.Term.App{q, m2, Bk.Term.Lab{j}} : Bk.Term}, vw: V.V2<(y => W.U<ds, ks, 1n+n, Bk.Term.Mat{k, h, m}, y>), (z => W.U<ds, ks, 1n+n, Bk.Term.Lab{j}, z>), (y => z => Bk.Term.App{q, y, z}), w>, i0: (@y: Bk.Term -> @z: W.U<ds, ks, 1n+n, m, y> -> N.Ahead<ds, ks, n, m2, y>)) -> N.Ahead<ds, ks, n, u, w>:
  match vw:
    case V.V2{+c1, +c2, q0, q1, +e_}:
      fwd.miss.l(ds, ks, n, u, w, q, j, k, h, m, m2, ne, eu, c1, c2, e_, V.view(ds, ks, 1n+n, Bk.Term.Mat{k, h, m}, c1, q0), V.view(ds, ks, 1n+n, Bk.Term.Lab{j}, c2, q1), i0)

def fwd.cast.j(+ds: W.Defs(), +ks: W.Names(), +n: Nat, -u: Bk.Term, -w: Bk.Term, +c1: Bk.Term, +c2: Bk.Term, +c3: Bk.Term, +e_: {w == Bk.Term.Rwt{c1, c2, c3} : Bk.Term}, +e1: {c1 == Bk.Term.Rfl{} : Bk.Term}, j0: N.Ahead<ds, ks, n, u, c3>) -> N.Ahead<ds, ks, n, u, w>:
  match j0:
    case N.Ahead{+g2, +p0, +r0}:
      N.Ahead{g2, MP.Step.cast{c2, c3, p0, Equal.trans(Bk.Term, w, Bk.Term.Rwt{c1, c2, c3}, Bk.Term.Rwt{Bk.Term.Rfl{}, c2, c3}, e_, Equal.cong(Bk.Term, Bk.Term, s => Bk.Term.Rwt{s, c2, c3}, c1, Bk.Term.Rfl{}, e1))}, r0}

def fwd.cast(+ds: W.Defs(), +ks: W.Names(), +n: Nat, -u: Bk.Term, -w: Bk.Term, +P0: Bk.Term, +f: Bk.Term, vw: V.V3<(y => W.U<ds, ks, 1n+n, Bk.Term.Rfl{}, y>), (z => W.U<ds, ks, 1n+n, P0, z>), (o => W.U<ds, ks, 1n+n, f, o>), (y => z => o => Bk.Term.Rwt{y, z, o}), w>, i0: (@y: Bk.Term -> @z: W.U<ds, ks, 1n+n, f, y> -> N.Ahead<ds, ks, n, u, y>)) -> N.Ahead<ds, ks, n, u, w>:
  match vw:
    case V.V3{+c1, +c2, +c3, q0, q1, q2, +e_}:
      fwd.cast.j(ds, ks, n, u, w, c1, c2, c3, e_, V.view(ds, ks, 1n+n, Bk.Term.Rfl{}, c1, q0), i0(c3, q2))

# a term that stays
def fwd.stay(+ds: W.Defs(), +ks: W.Names(), +n: Nat, -u: Bk.Term, -w: Bk.Term, +c: Bk.Term, +x: Bk.Term, eu: {u == c : Bk.Term}, ew: {w == x : Bk.Term}, r: W.U<ds, ks, n, c, x>) -> N.Ahead<ds, ks, n, u, w>:
  N.Ahead{x, (%Equal.sym(Bk.Term, w, x, ew) : MP.Step<D.Defs.keep(ds, ks), _, x>; MP.Step.of(D.Defs.keep(ds, ks), x, x, P.refl(D.Defs.keep(ds, ks), x))), (%Equal.sym(Bk.Term, u, c, eu) : W.U<ds, ks, n, _, x>; r)}

def fwd.efq(+ds: W.Defs(), +ks: W.Names(), +n: Nat, -u: Bk.Term, -w: Bk.Term, eu: {u == Bk.Term.Efq{} : Bk.Term}, vw: V.VEfq<ks, w>) -> N.Ahead<ds, ks, n, u, w>:
  match vw:
    case V.VEfq.same{ew}:
      fwd.stay(ds, ks, n, u, w, Bk.Term.Efq{}, Bk.Term.Efq{}, eu, ew, W.U.efq{{==}, {==}})
    case V.VEfq.hid{+k, +hk, ew}:
      fwd.stay(ds, ks, n, u, w, Bk.Term.Efq{}, Bk.Term.Ref{k}, eu, ew, W.U.hid{k, hk, {==}, {==}})

def low_ref(+ds: W.Defs(), +ks: W.Names(), +n: Nat, -w: Bk.Term, -t: Bk.Term, +k: W.Name(), q: W.U<ds, ks, 1n+n, t, w>, et: {t == Bk.Term.Ref{k} : Bk.Term}) -> W.U<ds, ks, n, Bk.Term.Ref{k}, w>:
  %et : W.U<ds, ks, n, _, w>
  W.lower(ds, ks, 1n+n, t, w, q)

# a new name that is not unfolded stays
def fwd.ref(+ds: W.Defs(), +ks: W.Names(), +n: Nat, -u: Bk.Term, -w: Bk.Term, +w1: Bk.Term, +e1: {w1 == w : Bk.Term}, +k: W.Name(), eu: {u == Bk.Term.Ref{k} : Bk.Term}, r: W.U<ds, ks, n, Bk.Term.Ref{k}, w>) -> N.Ahead<ds, ks, n, u, w>:
  fwd.stay(ds, ks, n, u, w, Bk.Term.Ref{k}, w1, eu, Equal.sym(Bk.Term, w1, w, e1), (%Equal.sym(Bk.Term, w1, w, e1) : W.U<ds, ks, n, Bk.Term.Ref{k}, _>; r))

def fwd.old(+ds: W.Defs(), +ks: W.Names(), +n: Nat, -u: Bk.Term, -w: Bk.Term, +u1: Bk.Term, +e1: {u1 == u : Bk.Term}, +hw: {Sl.Defs.within(D.Defs.keep(ds, ks), ks) == True{} : Bool}, +k: W.Name(), +nm: W.Name(), +T: Bk.Term, +o: Bool, +eg: {Ev.Book.get(D.Defs.keep(ds, ks), k) == Some{Bk.Def{nm, T, u1, o}} : Maybe<Bk.Def>}, ec: {Th.Term.is_closed(u1, 0n) == True{} : Bool}, ew: {w == Bk.Term.Ref{k} : Bk.Term}) -> N.Ahead<ds, ks, n, u, w>:
  N.Ahead{u1, MP.Step.delta{k, nm, T, o, eg, ec, ew}, (%e1 : W.U<ds, ks, n, _, u1>; Hi.same(u1, ds, ks, n, K.and.r(Sl.Term.within(T, ks), Sl.Term.within(u1, ks), V.in_def(ds, ks, k, nm, T, u1, o, hw, eg))))}

# the def of a kept name is the same in the part; a new name has its body, one name less deep, already
def fwd.delta.g(+ds: W.Defs(), +ks: W.Names(), +n: Nat, -u: Bk.Term, -w: Bk.Term, +u1: Bk.Term, +e1: {u1 == u : Bk.Term}, +hw: {Sl.Defs.within(D.Defs.keep(ds, ks), ks) == True{} : Bool}, +k: W.Name(), +nm: W.Name(), +T: Bk.Term, +o: Bool, +eg: {Ev.Book.get(ds, k) == Some{Bk.Def{nm, T, u1, o}} : Maybe<Bk.Def>}, +ec: {Th.Term.is_closed(u1, 0n) == True{} : Bool}, vw: V.VRef<ds, ks, 1n+n, k, w>) -> N.Ahead<ds, ks, n, u, w>:
  match vw:
    case V.VRef.old{+hk, +ew}:
      fwd.old(ds, ks, n, u, w, u1, e1, hw, k, nm, T, o, (%Pb.get_keep(ds, ks, k, hk) : {_ == Some{Bk.Def{nm, T, u1, o}} : Maybe<Bk.Def>}; eg), ec, ew)
    case V.VRef.cut{en, ew}:
      V.nat_no(N.Ahead<ds, ks, n, u, w>, n, en)
    case V.VRef.out{eo, ew}:
      K.ft(N.Ahead<ds, ks, n, u, w>, Equal.trans(Bool, True{}, Th.Term.is_closed(u1, 0n), False{}, Equal.sym(Bool, Th.Term.is_closed(u1, 0n), True{}, ec), (%eg : {W.Unf(_) == False{} : Bool}; eo)))
    case V.VRef.new{+nm2, +T2, +v2, +o2, +x, +eg2, +r, +ew}:
      fwd.stay(ds, ks, n, u, w, v2, x, Equal.sym(Bk.Term, v2, u, Equal.trans(Bk.Term, v2, u1, u, V.one_body(Ev.Book.get(ds, k), nm2, T2, v2, o2, nm, T, u1, o, eg2, eg), e1)), ew, r)

def fwd.delta(+ds: W.Defs(), +ks: W.Names(), +n: Nat, -u: Bk.Term, -w: Bk.Term, g: MP.Got<u>, +hw: {Sl.Defs.within(D.Defs.keep(ds, ks), ks) == True{} : Bool}, +k: W.Name(), +nm: W.Name(), +T: Bk.Term, +o: Bool, +eg: {Ev.Book.get(ds, k) == Some{Bk.Def{nm, T, u, o}} : Maybe<Bk.Def>}, +ec: {Th.Term.is_closed(u, 0n) == True{} : Bool}, vw: V.VRef<ds, ks, 1n+n, k, w>) -> N.Ahead<ds, ks, n, u, w>:
  match g:
    case MP.Got{+u1, +e1}:
      fwd.delta.g(ds, ks, n, u, w, u1, e1, hw, k, nm, T, o, (%Equal.sym(Bk.Term, u1, u, e1) : {Ev.Book.get(ds, k) == Some{Bk.Def{nm, T, _, o}} : Maybe<Bk.Def>}; eg), (%Equal.sym(Bk.Term, u1, u, e1) : {Th.Term.is_closed(_, 0n) == True{} : Bool}; ec), vw)

# All rules
# ---------

def fwd(+ds: W.Defs(), +ks: W.Names(), +hw: {Sl.Defs.within(D.Defs.keep(ds, ks), ks) == True{} : Bool}, +n: Nat, -t: Bk.Term, -u: Bk.Term, s: MP.Step<ds, t, u>, +w: Bk.Term, q: W.U<ds, ks, 1n+n, t, w>) -> N.Ahead<ds, ks, n, u, w>:
  match s:
    case MP.Step.var{+i, +et, +eu}:
      fwd.stay(ds, ks, n, u, w, Bk.Term.Var{i}, Bk.Term.Var{i}, eu, (%et : V.View(ds, ks, 1n+n, _, w); V.view(ds, ks, 1n+n, t, w, q)), W.U.var{i, {==}, {==}})
    case MP.Step.enu{+ns, +et, +eu}:
      fwd.stay(ds, ks, n, u, w, Bk.Term.Enu{ns}, Bk.Term.Enu{ns}, eu, (%et : V.View(ds, ks, 1n+n, _, w); V.view(ds, ks, 1n+n, t, w, q)), W.U.enu{ns, {==}, {==}})
    case MP.Step.lab{+k, +et, +eu}:
      fwd.stay(ds, ks, n, u, w, Bk.Term.Lab{k}, Bk.Term.Lab{k}, eu, (%et : V.View(ds, ks, 1n+n, _, w); V.view(ds, ks, 1n+n, t, w, q)), W.U.lab{k, {==}, {==}})
    case MP.Step.rfl{+et, +eu}:
      fwd.stay(ds, ks, n, u, w, Bk.Term.Rfl{}, Bk.Term.Rfl{}, eu, (%et : V.View(ds, ks, 1n+n, _, w); V.view(ds, ks, 1n+n, t, w, q)), W.U.rfl{{==}, {==}})
    case MP.Step.efq{+et, +eu}:
      fwd.efq(ds, ks, n, u, w, eu, (%et : V.View(ds, ks, 1n+n, _, w); V.view(ds, ks, 1n+n, t, w, q)))
    case MP.Step.ref{+k, +et, +eu}:
      fwd.ref(ds, ks, n, u, w, w, {==}, k, eu, low_ref(ds, ks, n, w, t, k, q, et))
    case MP.Step.ann{+x, +x2, +T, +T2, px, pT, +et, +eu}:
      N.fwd.ann(ds, ks, n, u, w, x, x2, T, T2, eu, (%et : V.View(ds, ks, 1n+n, _, w); V.view(ds, ks, 1n+n, t, w, q)), y => z => fwd(ds, ks, hw, n, x, x2, px, y, z), y => z => fwd(ds, ks, hw, n, T, T2, pT, y, z))
    case MP.Step.lett{+q0, +v, +v2, +f, +f2, pv, pf, +et, +eu}:
      N.fwd.lett(ds, ks, n, u, w, q0, v, v2, f, f2, eu, (%et : V.View(ds, ks, 1n+n, _, w); V.view(ds, ks, 1n+n, t, w, q)), y => z => fwd(ds, ks, hw, n, v, v2, pv, y, z), y => z => fwd(ds, ks, hw, n, f, f2, pf, y, z))
    case MP.Step.typ{+g, +g2, pg, +et, +eu}:
      N.fwd.typ(ds, ks, n, u, w, g, g2, eu, (%et : V.View(ds, ks, 1n+n, _, w); V.view(ds, ks, 1n+n, t, w, q)), y => z => fwd(ds, ks, hw, n, g, g2, pg, y, z))
    case MP.Step.min{+a, +a2, +b, +b2, pa, pb, +et, +eu}:
      N.fwd.min(ds, ks, n, u, w, a, a2, b, b2, eu, (%et : V.View(ds, ks, 1n+n, _, w); V.view(ds, ks, 1n+n, t, w, q)), y => z => fwd(ds, ks, hw, n, a, a2, pa, y, z), y => z => fwd(ds, ks, hw, n, b, b2, pb, y, z))
    case MP.Step.all{+q0, +A, +A2, +B, +B2, pA, pB, +et, +eu}:
      N.fwd.all(ds, ks, n, u, w, q0, A, A2, B, B2, eu, (%et : V.View(ds, ks, 1n+n, _, w); V.view(ds, ks, 1n+n, t, w, q)), y => z => fwd(ds, ks, hw, n, A, A2, pA, y, z), y => z => fwd(ds, ks, hw, n, B, B2, pB, y, z))
    case MP.Step.lam{+q0, +p, +f, +f2, pf, +ep, +et, +eu}:
      N.fwd.lam(ds, ks, n, u, w, q0, p, ep, f, f2, eu, (%et : V.View(ds, ks, 1n+n, _, w); V.view(ds, ks, 1n+n, t, w, q)), y => z => fwd(ds, ks, hw, n, f, f2, pf, y, z))
    case MP.Step.app{+q0, +f, +f2, +x, +x2, pf, px, +et, +eu}:
      N.fwd.app(ds, ks, n, u, w, q0, f, f2, x, x2, eu, (%et : V.View(ds, ks, 1n+n, _, w); V.view(ds, ks, 1n+n, t, w, q)), y => z => fwd(ds, ks, hw, n, f, f2, pf, y, z), y => z => fwd(ds, ks, hw, n, x, x2, px, y, z))
    case MP.Step.sig{+q0, +A, +A2, +B, +B2, pA, pB, +et, +eu}:
      N.fwd.sig(ds, ks, n, u, w, q0, A, A2, B, B2, eu, (%et : V.View(ds, ks, 1n+n, _, w); V.view(ds, ks, 1n+n, t, w, q)), y => z => fwd(ds, ks, hw, n, A, A2, pA, y, z), y => z => fwd(ds, ks, hw, n, B, B2, pB, y, z))
    case MP.Step.tup{+q0, +a, +a2, +b, +b2, pa, pb, +et, +eu}:
      N.fwd.tup(ds, ks, n, u, w, q0, a, a2, b, b2, eu, (%et : V.View(ds, ks, 1n+n, _, w); V.view(ds, ks, 1n+n, t, w, q)), y => z => fwd(ds, ks, hw, n, a, a2, pa, y, z), y => z => fwd(ds, ks, hw, n, b, b2, pb, y, z))
    case MP.Step.prj{+h, +h2, ph, +et, +eu}:
      N.fwd.prj(ds, ks, n, u, w, h, h2, eu, (%et : V.View(ds, ks, 1n+n, _, w); V.view(ds, ks, 1n+n, t, w, q)), y => z => fwd(ds, ks, hw, n, h, h2, ph, y, z))
    case MP.Step.mat{+k, +h, +h2, +m, +m2, ph, pm, +et, +eu}:
      N.fwd.mat(ds, ks, n, u, w, k, h, h2, m, m2, eu, (%et : V.View(ds, ks, 1n+n, _, w); V.view(ds, ks, 1n+n, t, w, q)), y => z => fwd(ds, ks, hw, n, h, h2, ph, y, z), y => z => fwd(ds, ks, hw, n, m, m2, pm, y, z))
    case MP.Step.eql{+a, +a2, +b, +b2, +T, +T2, pa, pb, pT, +et, +eu}:
      N.fwd.eql(ds, ks, n, u, w, a, a2, b, b2, T, T2, eu, (%et : V.View(ds, ks, 1n+n, _, w); V.view(ds, ks, 1n+n, t, w, q)), y => z => fwd(ds, ks, hw, n, a, a2, pa, y, z), y => z => fwd(ds, ks, hw, n, b, b2, pb, y, z), y => z => fwd(ds, ks, hw, n, T, T2, pT, y, z))
    case MP.Step.rwt{+e, +e2, +P, +P2, +f, +f2, pe, pP, pf, +et, +eu}:
      N.fwd.rwt(ds, ks, n, u, w, e, e2, P, P2, f, f2, eu, (%et : V.View(ds, ks, 1n+n, _, w); V.view(ds, ks, 1n+n, t, w, q)), y => z => fwd(ds, ks, hw, n, e, e2, pe, y, z), y => z => fwd(ds, ks, hw, n, P, P2, pP, y, z), y => z => fwd(ds, ks, hw, n, f, f2, pf, y, z))
    case MP.Step.delta{+k, +nm, +T, +o, +eg, +ec, +et}:
      fwd.delta(ds, ks, n, u, w, MP.Got.of(u, Ev.Book.get(ds, k), nm, T, o, eg), hw, k, nm, T, o, eg, ec, (%et : V.View(ds, ks, 1n+n, _, w); V.view(ds, ks, 1n+n, t, w, q)))
    case MP.Step.unann{+x, +T, px, +et}:
      fwd.unann(ds, ks, n, u, w, x, T, (%et : V.View(ds, ks, 1n+n, _, w); V.view(ds, ks, 1n+n, t, w, q)), y => z => fwd(ds, ks, hw, n, x, u, px, y, z))
    case MP.Step.unlet{+q0, +v, +v2, +f, +f2, pv, pf, +et, +eu}:
      N.fwd.unlet(ds, ks, n, u, w, q0, v, v2, f, f2, eu, (%et : V.View(ds, ks, 1n+n, _, w); V.view(ds, ks, 1n+n, t, w, q)), y => z => fwd(ds, ks, hw, n, v, v2, pv, y, z), y => z => fwd(ds, ks, hw, n, f, f2, pf, y, z))
    case MP.Step.beta{+q0, +p, +f, +f2, +x, +x2, pf, px, +et, +eu}:
      fwd.beta(ds, ks, n, u, w, q0, p, f, f2, x, x2, eu, (%et : V.View(ds, ks, 1n+n, _, w); V.view(ds, ks, 1n+n, t, w, q)), y => z => fwd(ds, ks, hw, n, f, f2, pf, y, z), y => z => fwd(ds, ks, hw, n, x, x2, px, y, z))
    case MP.Step.split{+q0, +r, +h, +h2, +a, +a2, +b, +b2, ph, pa, pb, +et, +eu}:
      fwd.split(ds, ks, n, u, w, q0, r, h, h2, a, a2, b, b2, eu, (%et : V.View(ds, ks, 1n+n, _, w); V.view(ds, ks, 1n+n, t, w, q)), y => z => fwd(ds, ks, hw, n, h, h2, ph, y, z), y => z => fwd(ds, ks, hw, n, a, a2, pa, y, z), y => z => fwd(ds, ks, hw, n, b, b2, pb, y, z))
    case MP.Step.hit{+q0, +k, +h, +m, ph, +et}:
      fwd.hit(ds, ks, n, u, w, q0, k, h, m, (%et : V.View(ds, ks, 1n+n, _, w); V.view(ds, ks, 1n+n, t, w, q)), y => z => fwd(ds, ks, hw, n, h, u, ph, y, z))
    case MP.Step.miss{+q0, +j, +k, +h, +m, +m2, pm, +ne, +et, +eu}:
      fwd.miss(ds, ks, n, u, w, q0, j, k, h, m, m2, ne, eu, (%et : V.View(ds, ks, 1n+n, _, w); V.view(ds, ks, 1n+n, t, w, q)), y => z => fwd(ds, ks, hw, n, m, m2, pm, y, z))
    case MP.Step.cast{+P0, +f, pf, +et}:
      fwd.cast(ds, ks, n, u, w, P0, f, (%et : V.View(ds, ks, 1n+n, _, w); V.view(ds, ks, 1n+n, t, w, q)), y => z => fwd(ds, ks, hw, n, f, u, pf, y, z))
    case MP.Step.meet{+a, +a2, +b, +b2, pa, pb, +et, +eu}:
      N.fwd.meet(ds, ks, n, u, w, a, a2, b, b2, eu, (%et : V.View(ds, ks, 1n+n, _, w); V.view(ds, ks, 1n+n, t, w, q)), y => z => fwd(ds, ks, hw, n, a, a2, pa, y, z), y => z => fwd(ds, ks, hw, n, b, b2, pb, y, z))

# Runs of steps
# -------------

def Len(-ds: W.Defs(), -t: Bk.Term, -u: Bk.Term, r: MF.Run<ds, t, u>) -> Nat:
  match r:
    case MF.Run.refl{_}:
      0n
    case MF.Run.step{m, _, rest}:
      1n+Len(ds, m, u, rest)

type Aheads<-ds: W.Defs(), -ks: W.Names(), -u: Bk.Term, -w: Bk.Term> is Data:
  Aheads{w2: Bk.Term, p: MF.Run<D.Defs.keep(ds, ks), w, w2>, r: W.U<ds, ks, 0n, u, w2>}

def fwds.add(-ds: W.Defs(), -ks: W.Names(), -u: Bk.Term, -w: Bk.Term, +m: Bk.Term, p: MP.Step<D.Defs.keep(ds, ks), w, m>, h: Aheads<ds, ks, u, m>) -> Aheads<ds, ks, u, w>:
  match h:
    case Aheads{+w2, ps, r}:
      Aheads{w2, MF.Run.step{m, p, ps}, r}

def fwds.on(-ds: W.Defs(), -ks: W.Names(), -n: Nat, -m: Bk.Term, -u: Bk.Term, -w: Bk.Term, h: N.Ahead<ds, ks, n, m, w>, go: @y: Bk.Term -> @z: W.U<ds, ks, n, m, y> -> Aheads<ds, ks, u, y>) -> Aheads<ds, ks, u, w>:
  match h:
    case N.Ahead{+w2, p, r}:
      fwds.add(ds, ks, u, w, w2, p, go(w2, r))

# n steps of t are steps of w in the part, when U goes n names deep
def fwds(+ds: W.Defs(), +ks: W.Names(), +hw: {Sl.Defs.within(D.Defs.keep(ds, ks), ks) == True{} : Bool}, -t: Bk.Term, -u: Bk.Term, r: MF.Run<ds, t, u>, +w: Bk.Term, q: W.U<ds, ks, Len(ds, t, u, r), t, w>) -> Aheads<ds, ks, u, w>:
  match r:
    case MF.Run.refl{e}:
      Aheads{w, MF.Run.refl{{==}}, (%e : W.U<ds, ks, 0n, _, w>; q)}
    case MF.Run.step{+m, p, +rest}:
      fwds.on(ds, ks, Len(ds, m, u, rest), m, u, w, fwd(ds, ks, hw, Len(ds, m, u, rest), t, m, p, w, q), y => z => fwds(ds, ks, hw, m, u, rest, y, z))
