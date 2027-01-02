# recode: the walk along both codes
# ================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Select/proofs/join_env.bend as E
import ../../Select/proofs/join_sym.bend as Y
import ../impl.bend as Rc
import ./twin.bend as Js
import ./know.bend as Kn
import ./eq.bend as Q
import ./run.bend as Rn
import ./step.bend as St
import ./ins.bend as In
import ./is.bend as Is
import ./state.bend as Sa
import ./next.bend as Nx
import ./near.bend as Nr
import ./wrap.bend as Wr
import ./write.bend as Wt
import ./end.bend as En
import ./last.bend as La
import ../../Select/proofs/tree_view.bend as Tre
import ./terms.bend as Te

# The element before the size
# ---------------------------

def Goal(+p: Js.Twin, +h: Fl.Code, +e0: Fl.Code, +a: Fl.Atom, +w: Rc.Wrap, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +D: Fl.Code) -> Type:
  @ihh: Sa.Ih(p, h) -> @ihe: Sa.Ih(p, e0) -> @h1: K.Yes(Rc.Same.code(h, Rc.Mode.wrap{w}, Rc.Code.one(D), Rc.Levels.add(ls, None{}), m, ks)) -> @h2: K.Yes(Rc.Same.code(e0, Rc.Mode.same{}, Rc.Code.two(Rc.Code.two(D)), ls, m, ks)) -> Rn.Seg(p, St.At(Fl.Code.len{a, h, e0}, e, F), St.At(D, g, F))

def wrap.if(b: Bool, +W: Rc.Wrap, +w: Rc.Wrap, h: {Rc.Wrap.if(b, W) == Some{w} : Maybe<&2, Rc.Wrap>}) -> K.P2(K.Yes(b), {W == w : Rc.Wrap}):
  match b:
    case True{}:
      ({==}, K.some.inj(Rc.Wrap, W, w, h))
    case False{}:
      K.none.some(Rc.Wrap, K.P2(K.Yes(b), {W == w : Rc.Wrap}), w, h)

def read.vals(+p: Js.Twin, +h: Fl.Code, +e0: Fl.Code, +a: Fl.Atom, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +b: Fl.Atom, +k: Fl.Atom, +x: Fl.Atom, +a2: Fl.Atom, +f: Fl.Code, +d1: Fl.Code, +d2: Fl.Code, +inv: Kn.Inv(ls, m, ks, e, g), ihh: Sa.Ih(p, h), ihe: Sa.Ih(p, e0), +h1: K.Yes(Rc.Same.code(h, Rc.Mode.wrap{Te.start.more(b, x, ls, f, m)}, d1, Rc.Levels.add(ls, None{}), m, ks)), +h2: K.Yes(Te.code.same3(e0, d2, ls, m, ks)), +t: K.Yes(Rc.Atom.is(ls, a, b) && (Fl.Atom.is_nil(k) && (Rc.Atom.is(ls, a, a2) && (Rc.Atom.is_there(x, m))))), +ba2: Kn.Both(e, a, g, a2), ba: Kn.Both(e, a, g, b), hx: Hp.Ex(Fl.Val, X => Sa.Is(g, x, X))) -> Rn.Seg(p, St.At(Fl.Code.len{a, h, e0}, e, F), St.At(Fl.Code.at{b, k, x, d1, Fl.Code.len{a2, f, d2}}, g, F)):
  match ba hx:
    case Tuple{+A, Tuple{+ea, gb}} Tuple{+X, hx0}:
      +t1 = St.At(Fl.Code.at{b, k, x, d1, Fl.Code.len{a2, f, d2}}, g, F)
      Rn.old.do(p, Fl.State{Fl.Code.len{a, h, e0}, e, F}, t1, fi => (%Nr.len.step(Js.Raw(p), e, F, a, h, e0, A, Fl.Val.size(A), ea, {==}) : Rn.Seg(p, _, t1); Nr.read.size(p, h, e0, ihh, ihe, b, k, x, a2, f, d1, d2, ls, m, ks, e, g, F, inv, A, X, gb, K.and.l(Fl.Atom.is_nil(k), Rc.Atom.is(ls, a, a2) && (Rc.Atom.is_there(x, m)), K.and.r(Rc.Atom.is(ls, a, b), Fl.Atom.is_nil(k) && (Rc.Atom.is(ls, a, a2) && (Rc.Atom.is_there(x, m))), t)), hx0, Kn.both.of(a, a2, e, g, A, ba2, ea), Nr.term.un(e, a, A, ea, fi), h1, h2, Tre.sized(A))))

def write.vals(+p: Js.Twin, +h: Fl.Code, +e0: Fl.Code, +a: Fl.Atom, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +b: Fl.Atom, +k: Fl.Atom, +x: Fl.Atom, +v0: Fl.Atom, +a2: Fl.Atom, +f: Fl.Code, +d1: Fl.Code, +d2: Fl.Code, +inv: Kn.Inv(ls, m, ks, e, g), ihh: Sa.Ih(p, h), ihe: Sa.Ih(p, e0), +h1: K.Yes(Rc.Same.code(h, Rc.Mode.wrap{Te.start.of2(v0, b, x, ls, f, m)}, d1, Rc.Levels.add(ls, None{}), m, ks)), +h2: K.Yes(Te.code.same3(e0, d2, ls, m, ks)), +t: K.Yes(Rc.Atom.is(ls, a, b) && (Fl.Atom.is_nil(k) && (Rc.Atom.is(ls, a, a2) && (Rc.Atom.is_there(x, m) && (Rc.Atom.is_there(v0, m)))))), +ba2: Kn.Both(e, a, g, a2), ba: Kn.Both(e, a, g, b), hx: Hp.Ex(Fl.Val, X => Sa.Is(g, x, X)), hv: Hp.Ex(Fl.Val, V => Sa.Is(g, v0, V))) -> Rn.Seg(p, St.At(Fl.Code.len{a, h, e0}, e, F), St.At(Fl.Code.put{b, k, x, v0, d1, Fl.Code.len{a2, f, d2}}, g, F)):
  match ba hx hv:
    case Tuple{+A, Tuple{+ea, gb}} Tuple{+X, hx0} Tuple{+V, hv0}:
      +t1 = St.At(Fl.Code.put{b, k, x, v0, d1, Fl.Code.len{a2, f, d2}}, g, F)
      Rn.old.do(p, Fl.State{Fl.Code.len{a, h, e0}, e, F}, t1, fi => (%Nr.len.step(Js.Raw(p), e, F, a, h, e0, A, Fl.Val.size(A), ea, {==}) : Rn.Seg(p, _, t1); Nr.write.size(p, h, e0, ihh, ihe, b, k, x, v0, a2, f, d1, d2, ls, m, ks, e, g, F, inv, A, X, V, gb, K.and.l(Fl.Atom.is_nil(k), Rc.Atom.is(ls, a, a2) && (Rc.Atom.is_there(x, m) && (Rc.Atom.is_there(v0, m))), K.and.r(Rc.Atom.is(ls, a, b), Fl.Atom.is_nil(k) && (Rc.Atom.is(ls, a, a2) && (Rc.Atom.is_there(x, m) && (Rc.Atom.is_there(v0, m)))), t)), hx0, hv0, Kn.both.of(a, a2, e, g, A, ba2, ea), Nr.term.un(e, a, A, ea, fi), h1, h2, Tre.sized(A))))

def near(d: Fl.Code, +p: Js.Twin, +h: Fl.Code, +e0: Fl.Code, +a: Fl.Atom, +w: Rc.Wrap, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +inv: Kn.Inv(ls, m, ks, e, g), q: {Rc.Mode.near(ls, a, d, m) == Some{w} : Maybe<&2, Rc.Wrap>}) -> Goal(p, h, e0, a, w, ls, m, ks, e, g, F, d):
  match d:
    case Fl.Code.op{+o0z, +cz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, d), w, q)
    case Fl.Code.push{+fz, +lz, +cz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, d), w, q)
    case Fl.Code.open{+az, +cz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, d), w, q)
    case Fl.Code.split{+qz, +az, +cz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, d), w, q)
    case Fl.Code.unpair{+az, +cz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, d), w, q)
    case Fl.Code.pair{+qz, +az, +cz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, d), w, q)
    case Fl.Code.data{+az, +cz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, d), w, q)
    case Fl.Code.rfl{+az, +cz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, d), w, q)
    case Fl.Code.mat{+az, +kz, +cz, +dz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, d), w, q)
    case Fl.Code.norm{+az, +cz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, d), w, q)
    case Fl.Code.arm{+az, +kz, +n0z, +cz, +oz, +dz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, d), w, q)
    case Fl.Code.more{+az, +cz, +dz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, d), w, q)
    case Fl.Code.num{+tz, +az, +cz, +dz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, d), w, q)
    case Fl.Code.test{+rz, +az, +bz, +cz, +dz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, d), w, q)
    case Fl.Code.len{+az, +cz, +dz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, d), w, q)
    case Fl.Code.at{+b, +k, +x, +d1, +d0}:
      match d0:
        case Fl.Code.op{+o0z2, +cz2}:
          K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.at{b, k, x, d1, d0}), w, q)
        case Fl.Code.push{+fz2, +lz2, +cz2}:
          K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.at{b, k, x, d1, d0}), w, q)
        case Fl.Code.open{+az2, +cz2}:
          K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.at{b, k, x, d1, d0}), w, q)
        case Fl.Code.split{+qz2, +az2, +cz2}:
          K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.at{b, k, x, d1, d0}), w, q)
        case Fl.Code.unpair{+az2, +cz2}:
          K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.at{b, k, x, d1, d0}), w, q)
        case Fl.Code.pair{+qz2, +az2, +cz2}:
          K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.at{b, k, x, d1, d0}), w, q)
        case Fl.Code.data{+az2, +cz2}:
          K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.at{b, k, x, d1, d0}), w, q)
        case Fl.Code.rfl{+az2, +cz2}:
          K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.at{b, k, x, d1, d0}), w, q)
        case Fl.Code.mat{+az2, +kz2, +cz2, +dz2}:
          K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.at{b, k, x, d1, d0}), w, q)
        case Fl.Code.norm{+az2, +cz2}:
          K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.at{b, k, x, d1, d0}), w, q)
        case Fl.Code.arm{+az2, +kz2, +n0z2, +cz2, +oz2, +dz2}:
          K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.at{b, k, x, d1, d0}), w, q)
        case Fl.Code.more{+az2, +cz2, +dz2}:
          K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.at{b, k, x, d1, d0}), w, q)
        case Fl.Code.num{+tz2, +az2, +cz2, +dz2}:
          K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.at{b, k, x, d1, d0}), w, q)
        case Fl.Code.test{+rz2, +az2, +bz2, +cz2, +dz2}:
          K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.at{b, k, x, d1, d0}), w, q)
        case Fl.Code.len{+a2, +f, +d2}:
          +t7 = Te.start.more(b, x, ls, f, m)
          +t6 = Rc.Atom.is(ls, a, b)
          +t5 = Fl.Atom.is_nil(k)
          +t4 = Rc.Atom.is(ls, a, a2)
          +t3 = Rc.Atom.is_there(x, m)
          {\{Tuple: +t => qw => (+t1 = K.and.r(t5, t4 && (t3), K.and.r(t6, t5 && (t4 && (t3)), t)); (ihh => ihe => h1 => h2 => read.vals(p, h, e0, a, ls, m, ks, e, g, F, b, k, x, a2, f, d1, d2, inv, ihh, ihe, (%Equal.sym(Rc.Wrap, t7, w, qw) : K.Yes(Rc.Same.code(h, Rc.Mode.wrap{_}, d1, Rc.Levels.add(ls, None{}), m, ks)); h1), h2, t, Kn.atom(ls, a, a2, e, g, Kn.inv.ls(ls, m, ks, e, g, inv), K.and.l(t4, t3, t1)), Kn.atom(ls, a, b, e, g, Kn.inv.ls(ls, m, ks, e, g, inv), K.and.l(t6, t5 && (t4 && (t3)), t)), Nr.there(x, g, m, Kn.inv.len(ls, m, ks, e, g, inv), K.and.r(t4, t3, t1))))); \{}} : @r2: K.P2(K.Yes(t6 && (t5 && (t4 && (t3)))), {t7 == w : Rc.Wrap}) -> Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.at{b, k, x, d1, Fl.Code.len{a2, f, d2}})}(wrap.if(t6 && (t5 && (t4 && (t3))), t7, w, q))
        case Fl.Code.at{+az2, +bz2, +b2z, +cz2, +dz2}:
          K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.at{b, k, x, d1, d0}), w, q)
        case Fl.Code.put{+az2, +bz2, +b2z, +xz, +cz2, +dz2}:
          K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.at{b, k, x, d1, d0}), w, q)
        case Fl.Code.ret{+az2}:
          K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.at{b, k, x, d1, d0}), w, q)
        case Fl.Code.eval{+az2}:
          K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.at{b, k, x, d1, d0}), w, q)
        case Fl.Code.app{+qz2, +az2, +bz2}:
          K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.at{b, k, x, d1, d0}), w, q)
        case Fl.Code.apply{+qz2, +az2, +bz2}:
          K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.at{b, k, x, d1, d0}), w, q)
        case Fl.Code.jump{+fz2, +lz2}:
          K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.at{b, k, x, d1, d0}), w, q)
        case Fl.Code.min{+az2, +bz2}:
          K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.at{b, k, x, d1, d0}), w, q)
        case Fl.Code.stuck{}:
          K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.at{b, k, x, d1, d0}), w, q)
    case Fl.Code.put{+b, +k, +x, +v0, +d1, +d0}:
      match d0:
        case Fl.Code.op{+o0z3, +cz3}:
          K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.put{b, k, x, v0, d1, d0}), w, q)
        case Fl.Code.push{+fz3, +lz3, +cz3}:
          K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.put{b, k, x, v0, d1, d0}), w, q)
        case Fl.Code.open{+az3, +cz3}:
          K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.put{b, k, x, v0, d1, d0}), w, q)
        case Fl.Code.split{+qz3, +az3, +cz3}:
          K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.put{b, k, x, v0, d1, d0}), w, q)
        case Fl.Code.unpair{+az3, +cz3}:
          K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.put{b, k, x, v0, d1, d0}), w, q)
        case Fl.Code.pair{+qz3, +az3, +cz3}:
          K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.put{b, k, x, v0, d1, d0}), w, q)
        case Fl.Code.data{+az3, +cz3}:
          K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.put{b, k, x, v0, d1, d0}), w, q)
        case Fl.Code.rfl{+az3, +cz3}:
          K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.put{b, k, x, v0, d1, d0}), w, q)
        case Fl.Code.mat{+az3, +kz3, +cz3, +dz3}:
          K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.put{b, k, x, v0, d1, d0}), w, q)
        case Fl.Code.norm{+az3, +cz3}:
          K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.put{b, k, x, v0, d1, d0}), w, q)
        case Fl.Code.arm{+az3, +kz3, +n0z3, +cz3, +oz3, +dz3}:
          K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.put{b, k, x, v0, d1, d0}), w, q)
        case Fl.Code.more{+az3, +cz3, +dz3}:
          K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.put{b, k, x, v0, d1, d0}), w, q)
        case Fl.Code.num{+tz3, +az3, +cz3, +dz3}:
          K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.put{b, k, x, v0, d1, d0}), w, q)
        case Fl.Code.test{+rz3, +az3, +bz3, +cz3, +dz3}:
          K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.put{b, k, x, v0, d1, d0}), w, q)
        case Fl.Code.len{+a22, +f2, +d22}:
          +t14 = Rc.Atom.is(ls, a, b)
          +t13 = Fl.Atom.is_nil(k)
          +t12 = Te.start.of2(v0, b, x, ls, f2, m)
          +t11 = Rc.Atom.is(ls, a, a22)
          +t10 = Rc.Atom.is_there(x, m)
          +t9 = Rc.Atom.is_there(v0, m)
          {\{Tuple: +t2 => qw2 => (+t8 = K.and.r(t13, t11 && (t10 && (t9)), K.and.r(t14, t13 && (t11 && (t10 && (t9))), t2)); (ihh2 => ihe2 => h12 => h22 => write.vals(p, h, e0, a, ls, m, ks, e, g, F, b, k, x, v0, a22, f2, d1, d22, inv, ihh2, ihe2, (%Equal.sym(Rc.Wrap, t12, w, qw2) : K.Yes(Rc.Same.code(h, Rc.Mode.wrap{_}, d1, Rc.Levels.add(ls, None{}), m, ks)); h12), h22, t2, Kn.atom(ls, a, a22, e, g, Kn.inv.ls(ls, m, ks, e, g, inv), K.and.l(t11, t10 && (t9), t8)), Kn.atom(ls, a, b, e, g, Kn.inv.ls(ls, m, ks, e, g, inv), K.and.l(t14, t13 && (t11 && (t10 && (t9))), t2)), Nr.there(x, g, m, Kn.inv.len(ls, m, ks, e, g, inv), K.and.l(t10, t9, K.and.r(t11, t10 && (t9), t8))), Nr.there(v0, g, m, Kn.inv.len(ls, m, ks, e, g, inv), K.and.r(t10, t9, K.and.r(t11, t10 && (t9), t8)))))); \{}} : @r22: K.P2(K.Yes(t14 && (t13 && (t11 && (t10 && (t9))))), {t12 == w : Rc.Wrap}) -> Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.put{b, k, x, v0, d1, Fl.Code.len{a22, f2, d22}})}(wrap.if(t14 && (t13 && (t11 && (t10 && (t9)))), t12, w, q))
        case Fl.Code.at{+az3, +bz3, +b2z2, +cz3, +dz3}:
          K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.put{b, k, x, v0, d1, d0}), w, q)
        case Fl.Code.put{+az3, +bz3, +b2z2, +xz2, +cz3, +dz3}:
          K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.put{b, k, x, v0, d1, d0}), w, q)
        case Fl.Code.ret{+az3}:
          K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.put{b, k, x, v0, d1, d0}), w, q)
        case Fl.Code.eval{+az3}:
          K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.put{b, k, x, v0, d1, d0}), w, q)
        case Fl.Code.app{+qz3, +az3, +bz3}:
          K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.put{b, k, x, v0, d1, d0}), w, q)
        case Fl.Code.apply{+qz3, +az3, +bz3}:
          K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.put{b, k, x, v0, d1, d0}), w, q)
        case Fl.Code.jump{+fz3, +lz3}:
          K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.put{b, k, x, v0, d1, d0}), w, q)
        case Fl.Code.min{+az3, +bz3}:
          K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.put{b, k, x, v0, d1, d0}), w, q)
        case Fl.Code.stuck{}:
          K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.put{b, k, x, v0, d1, d0}), w, q)
    case Fl.Code.ret{+az}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, d), w, q)
    case Fl.Code.eval{+az}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, d), w, q)
    case Fl.Code.app{+qz, +az, +bz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, d), w, q)
    case Fl.Code.apply{+qz, +az, +bz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, d), w, q)
    case Fl.Code.jump{+fz, +lz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, d), w, q)
    case Fl.Code.min{+az, +bz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, d), w, q)
    case Fl.Code.stuck{}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, d), w, q)
