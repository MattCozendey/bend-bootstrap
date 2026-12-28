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

# The element before the size
# ---------------------------

def Goal(+p: Js.Twin, +h: Fl.Code, +e0: Fl.Code, +a: Fl.Atom, +w: Rc.Wrap, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +D: Fl.Code) -> Type:
  @ihh: Sa.Ih(p, h) -> @ihe: Sa.Ih(p, e0) -> @h1: Q.T(Rc.Same.code(h, Rc.Mode.wrap{w}, Rc.Code.one(D), Rc.Levels.add(ls, None{}), m, ks)) -> @h2: Q.T(Rc.Same.code(e0, Rc.Mode.same{}, Rc.Code.two(Rc.Code.two(D)), ls, m, ks)) -> Rn.Seg(p, St.At(Fl.Code.len{a, h, e0}, e, F), St.At(D, g, F))

def wrap.if(b: Bool, +W: Rc.Wrap, +w: Rc.Wrap, h: {Rc.Wrap.if(b, W) == Some{w} : Maybe<&2, Rc.Wrap>}) -> K.P2(Q.T(b), {W == w : Rc.Wrap}):
  match b:
    case True{}:
      ({==}, K.some.inj(Rc.Wrap, W, w, h))
    case False{}:
      K.none.some(Rc.Wrap, K.P2(Q.T(False{}), {W == w : Rc.Wrap}), w, h)

def read.vals(+p: Js.Twin, +h: Fl.Code, +e0: Fl.Code, +a: Fl.Atom, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +b: Fl.Atom, +k: Fl.Atom, +x: Fl.Atom, +a2: Fl.Atom, +f: Fl.Code, +d1: Fl.Code, +d2: Fl.Code, +inv: Kn.Inv(ls, m, ks, e, g), ihh: Sa.Ih(p, h), ihe: Sa.Ih(p, e0), +h1: Q.T(Rc.Same.code(h, Rc.Mode.wrap{Rc.Wrap.start(None{}, b, x, List.length(&2, Maybe<&2, Nat>, ls), f, Rc.Levels.more(ls, 1n, m), 1n+m)}, d1, Rc.Levels.add(ls, None{}), m, ks)), +h2: Q.T(Rc.Same.code(e0, Rc.Mode.same{}, d2, ls, m, ks)), +t: Q.T(Rc.Atom.is(ls, a, b) && (Fl.Atom.is_nil(k) && (Rc.Atom.is(ls, a, a2) && (Rc.Atom.is_there(x, m))))), +ba2: Kn.Both(e, a, g, a2), ba: Kn.Both(e, a, g, b), hx: Hp.Ex(Fl.Val, +X => Sa.Is(g, x, X))) -> Rn.Seg(p, St.At(Fl.Code.len{a, h, e0}, e, F), St.At(Fl.Code.at{b, k, x, d1, Fl.Code.len{a2, f, d2}}, g, F)):
  match ba hx:
    case Tuple{+A, Tuple{+ea, gb}} Tuple{+X, hx0}:
      Nr.read(p, h, e0, ihh, ihe, a, b, k, x, a2, f, d1, d2, ls, m, ks, e, g, F, inv, A, X, gb, K.and.l(Fl.Atom.is_nil(k), Rc.Atom.is(ls, a, a2) && (Rc.Atom.is_there(x, m)), K.and.r(Rc.Atom.is(ls, a, b), Fl.Atom.is_nil(k) && (Rc.Atom.is(ls, a, a2) && (Rc.Atom.is_there(x, m))), t)), hx0, Kn.both.of(a, a2, e, g, A, ba2, ea), ea, h1, h2)

def read.goal(+p: Js.Twin, +h: Fl.Code, +e0: Fl.Code, +a: Fl.Atom, +w: Rc.Wrap, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +b: Fl.Atom, +k: Fl.Atom, +x: Fl.Atom, +a2: Fl.Atom, +f: Fl.Code, +d1: Fl.Code, +d2: Fl.Code, +inv: Kn.Inv(ls, m, ks, e, g), r: K.P2(Q.T(Rc.Atom.is(ls, a, b) && (Fl.Atom.is_nil(k) && (Rc.Atom.is(ls, a, a2) && (Rc.Atom.is_there(x, m))))), {Rc.Wrap.start(None{}, b, x, List.length(&2, Maybe<&2, Nat>, ls), f, Rc.Levels.more(ls, 1n, m), 1n+m) == w : Rc.Wrap})) -> Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.at{b, k, x, d1, Fl.Code.len{a2, f, d2}}):
  match r:
    case Tuple{+t, qw}:
      ihh => ihe => h1 => h2 => read.vals(p, h, e0, a, ls, m, ks, e, g, F, b, k, x, a2, f, d1, d2, inv, ihh, ihe, (%Equal.sym(Rc.Wrap, Rc.Wrap.start(None{}, b, x, List.length(&2, Maybe<&2, Nat>, ls), f, Rc.Levels.more(ls, 1n, m), 1n+m), w, qw) : Q.T(Rc.Same.code(h, Rc.Mode.wrap{_}, d1, Rc.Levels.add(ls, None{}), m, ks)); h1), h2, t, Kn.atom(ls, a, a2, e, g, Kn.inv.ls(ls, m, ks, e, g, inv), K.and.l(Rc.Atom.is(ls, a, a2), Rc.Atom.is_there(x, m), K.and.r(Fl.Atom.is_nil(k), Rc.Atom.is(ls, a, a2) && (Rc.Atom.is_there(x, m)), K.and.r(Rc.Atom.is(ls, a, b), Fl.Atom.is_nil(k) && (Rc.Atom.is(ls, a, a2) && (Rc.Atom.is_there(x, m))), t)))), Kn.atom(ls, a, b, e, g, Kn.inv.ls(ls, m, ks, e, g, inv), K.and.l(Rc.Atom.is(ls, a, b), Fl.Atom.is_nil(k) && (Rc.Atom.is(ls, a, a2) && (Rc.Atom.is_there(x, m))), t)), Nr.there(x, g, m, Kn.inv.len(ls, m, ks, e, g, inv), K.and.r(Rc.Atom.is(ls, a, a2), Rc.Atom.is_there(x, m), K.and.r(Fl.Atom.is_nil(k), Rc.Atom.is(ls, a, a2) && (Rc.Atom.is_there(x, m)), K.and.r(Rc.Atom.is(ls, a, b), Fl.Atom.is_nil(k) && (Rc.Atom.is(ls, a, a2) && (Rc.Atom.is_there(x, m))), t)))))

def read.next(d0: Fl.Code, +p: Js.Twin, +h: Fl.Code, +e0: Fl.Code, +a: Fl.Atom, +w: Rc.Wrap, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +b: Fl.Atom, +k: Fl.Atom, +x: Fl.Atom, +d1: Fl.Code, +inv: Kn.Inv(ls, m, ks, e, g), q: {Rc.Mode.near(ls, a, Fl.Code.at{b, k, x, d1, d0}, m) == Some{w} : Maybe<&2, Rc.Wrap>}) -> Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.at{b, k, x, d1, d0}):
  match d0:
    case Fl.Code.op{+o0z, +cz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.at{b, k, x, d1, Fl.Code.op{o0z, cz}}), w, q)
    case Fl.Code.push{+fz, +lz, +cz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.at{b, k, x, d1, Fl.Code.push{fz, lz, cz}}), w, q)
    case Fl.Code.open{+az, +cz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.at{b, k, x, d1, Fl.Code.open{az, cz}}), w, q)
    case Fl.Code.split{+qz, +az, +cz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.at{b, k, x, d1, Fl.Code.split{qz, az, cz}}), w, q)
    case Fl.Code.unpair{+az, +cz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.at{b, k, x, d1, Fl.Code.unpair{az, cz}}), w, q)
    case Fl.Code.pair{+qz, +az, +cz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.at{b, k, x, d1, Fl.Code.pair{qz, az, cz}}), w, q)
    case Fl.Code.data{+az, +cz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.at{b, k, x, d1, Fl.Code.data{az, cz}}), w, q)
    case Fl.Code.rfl{+az, +cz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.at{b, k, x, d1, Fl.Code.rfl{az, cz}}), w, q)
    case Fl.Code.mat{+az, +kz, +cz, +dz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.at{b, k, x, d1, Fl.Code.mat{az, kz, cz, dz}}), w, q)
    case Fl.Code.norm{+az, +cz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.at{b, k, x, d1, Fl.Code.norm{az, cz}}), w, q)
    case Fl.Code.arm{+az, +kz, +n0z, +cz, +oz, +dz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.at{b, k, x, d1, Fl.Code.arm{az, kz, n0z, cz, oz, dz}}), w, q)
    case Fl.Code.more{+az, +cz, +dz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.at{b, k, x, d1, Fl.Code.more{az, cz, dz}}), w, q)
    case Fl.Code.num{+tz, +az, +cz, +dz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.at{b, k, x, d1, Fl.Code.num{tz, az, cz, dz}}), w, q)
    case Fl.Code.test{+rz, +az, +bz, +cz, +dz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.at{b, k, x, d1, Fl.Code.test{rz, az, bz, cz, dz}}), w, q)
    case Fl.Code.len{+a2, +f, +d2}:
      read.goal(p, h, e0, a, w, ls, m, ks, e, g, F, b, k, x, a2, f, d1, d2, inv, wrap.if(Rc.Atom.is(ls, a, b) && (Fl.Atom.is_nil(k) && (Rc.Atom.is(ls, a, a2) && (Rc.Atom.is_there(x, m)))), Rc.Wrap.start(None{}, b, x, List.length(&2, Maybe<&2, Nat>, ls), f, Rc.Levels.more(ls, 1n, m), 1n+m), w, q))
    case Fl.Code.at{+az, +bz, +b2z, +cz, +dz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.at{b, k, x, d1, Fl.Code.at{az, bz, b2z, cz, dz}}), w, q)
    case Fl.Code.put{+az, +bz, +b2z, +xz, +cz, +dz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.at{b, k, x, d1, Fl.Code.put{az, bz, b2z, xz, cz, dz}}), w, q)
    case Fl.Code.ret{+az}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.at{b, k, x, d1, Fl.Code.ret{az}}), w, q)
    case Fl.Code.eval{+az}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.at{b, k, x, d1, Fl.Code.eval{az}}), w, q)
    case Fl.Code.app{+qz, +az, +bz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.at{b, k, x, d1, Fl.Code.app{qz, az, bz}}), w, q)
    case Fl.Code.apply{+qz, +az, +bz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.at{b, k, x, d1, Fl.Code.apply{qz, az, bz}}), w, q)
    case Fl.Code.jump{+fz, +lz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.at{b, k, x, d1, Fl.Code.jump{fz, lz}}), w, q)
    case Fl.Code.min{+az, +bz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.at{b, k, x, d1, Fl.Code.min{az, bz}}), w, q)
    case Fl.Code.stuck{}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.at{b, k, x, d1, Fl.Code.stuck{}}), w, q)

def write.vals(+p: Js.Twin, +h: Fl.Code, +e0: Fl.Code, +a: Fl.Atom, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +b: Fl.Atom, +k: Fl.Atom, +x: Fl.Atom, +v0: Fl.Atom, +a2: Fl.Atom, +f: Fl.Code, +d1: Fl.Code, +d2: Fl.Code, +inv: Kn.Inv(ls, m, ks, e, g), ihh: Sa.Ih(p, h), ihe: Sa.Ih(p, e0), +h1: Q.T(Rc.Same.code(h, Rc.Mode.wrap{Rc.Wrap.start(Some{v0}, b, x, List.length(&2, Maybe<&2, Nat>, ls), f, Rc.Levels.more(ls, 1n, m), 1n+m)}, d1, Rc.Levels.add(ls, None{}), m, ks)), +h2: Q.T(Rc.Same.code(e0, Rc.Mode.same{}, d2, ls, m, ks)), +t: Q.T(Rc.Atom.is(ls, a, b) && (Fl.Atom.is_nil(k) && (Rc.Atom.is(ls, a, a2) && (Rc.Atom.is_there(x, m) && (Rc.Atom.is_there(v0, m)))))), +ba2: Kn.Both(e, a, g, a2), ba: Kn.Both(e, a, g, b), hx: Hp.Ex(Fl.Val, +X => Sa.Is(g, x, X)), hv: Hp.Ex(Fl.Val, +V => Sa.Is(g, v0, V))) -> Rn.Seg(p, St.At(Fl.Code.len{a, h, e0}, e, F), St.At(Fl.Code.put{b, k, x, v0, d1, Fl.Code.len{a2, f, d2}}, g, F)):
  match ba hx hv:
    case Tuple{+A, Tuple{+ea, gb}} Tuple{+X, hx0} Tuple{+V, hv0}:
      Nr.write(p, h, e0, ihh, ihe, a, b, k, x, v0, a2, f, d1, d2, ls, m, ks, e, g, F, inv, A, X, V, gb, K.and.l(Fl.Atom.is_nil(k), Rc.Atom.is(ls, a, a2) && (Rc.Atom.is_there(x, m) && (Rc.Atom.is_there(v0, m))), K.and.r(Rc.Atom.is(ls, a, b), Fl.Atom.is_nil(k) && (Rc.Atom.is(ls, a, a2) && (Rc.Atom.is_there(x, m) && (Rc.Atom.is_there(v0, m)))), t)), hx0, hv0, Kn.both.of(a, a2, e, g, A, ba2, ea), ea, h1, h2)

def write.goal(+p: Js.Twin, +h: Fl.Code, +e0: Fl.Code, +a: Fl.Atom, +w: Rc.Wrap, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +b: Fl.Atom, +k: Fl.Atom, +x: Fl.Atom, +v0: Fl.Atom, +a2: Fl.Atom, +f: Fl.Code, +d1: Fl.Code, +d2: Fl.Code, +inv: Kn.Inv(ls, m, ks, e, g), r: K.P2(Q.T(Rc.Atom.is(ls, a, b) && (Fl.Atom.is_nil(k) && (Rc.Atom.is(ls, a, a2) && (Rc.Atom.is_there(x, m) && (Rc.Atom.is_there(v0, m)))))), {Rc.Wrap.start(Some{v0}, b, x, List.length(&2, Maybe<&2, Nat>, ls), f, Rc.Levels.more(ls, 1n, m), 1n+m) == w : Rc.Wrap})) -> Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.put{b, k, x, v0, d1, Fl.Code.len{a2, f, d2}}):
  match r:
    case Tuple{+t, qw}:
      ihh => ihe => h1 => h2 => write.vals(p, h, e0, a, ls, m, ks, e, g, F, b, k, x, v0, a2, f, d1, d2, inv, ihh, ihe, (%Equal.sym(Rc.Wrap, Rc.Wrap.start(Some{v0}, b, x, List.length(&2, Maybe<&2, Nat>, ls), f, Rc.Levels.more(ls, 1n, m), 1n+m), w, qw) : Q.T(Rc.Same.code(h, Rc.Mode.wrap{_}, d1, Rc.Levels.add(ls, None{}), m, ks)); h1), h2, t, Kn.atom(ls, a, a2, e, g, Kn.inv.ls(ls, m, ks, e, g, inv), K.and.l(Rc.Atom.is(ls, a, a2), Rc.Atom.is_there(x, m) && (Rc.Atom.is_there(v0, m)), K.and.r(Fl.Atom.is_nil(k), Rc.Atom.is(ls, a, a2) && (Rc.Atom.is_there(x, m) && (Rc.Atom.is_there(v0, m))), K.and.r(Rc.Atom.is(ls, a, b), Fl.Atom.is_nil(k) && (Rc.Atom.is(ls, a, a2) && (Rc.Atom.is_there(x, m) && (Rc.Atom.is_there(v0, m)))), t)))), Kn.atom(ls, a, b, e, g, Kn.inv.ls(ls, m, ks, e, g, inv), K.and.l(Rc.Atom.is(ls, a, b), Fl.Atom.is_nil(k) && (Rc.Atom.is(ls, a, a2) && (Rc.Atom.is_there(x, m) && (Rc.Atom.is_there(v0, m)))), t)), Nr.there(x, g, m, Kn.inv.len(ls, m, ks, e, g, inv), K.and.l(Rc.Atom.is_there(x, m), Rc.Atom.is_there(v0, m), K.and.r(Rc.Atom.is(ls, a, a2), Rc.Atom.is_there(x, m) && (Rc.Atom.is_there(v0, m)), K.and.r(Fl.Atom.is_nil(k), Rc.Atom.is(ls, a, a2) && (Rc.Atom.is_there(x, m) && (Rc.Atom.is_there(v0, m))), K.and.r(Rc.Atom.is(ls, a, b), Fl.Atom.is_nil(k) && (Rc.Atom.is(ls, a, a2) && (Rc.Atom.is_there(x, m) && (Rc.Atom.is_there(v0, m)))), t))))), Nr.there(v0, g, m, Kn.inv.len(ls, m, ks, e, g, inv), K.and.r(Rc.Atom.is_there(x, m), Rc.Atom.is_there(v0, m), K.and.r(Rc.Atom.is(ls, a, a2), Rc.Atom.is_there(x, m) && (Rc.Atom.is_there(v0, m)), K.and.r(Fl.Atom.is_nil(k), Rc.Atom.is(ls, a, a2) && (Rc.Atom.is_there(x, m) && (Rc.Atom.is_there(v0, m))), K.and.r(Rc.Atom.is(ls, a, b), Fl.Atom.is_nil(k) && (Rc.Atom.is(ls, a, a2) && (Rc.Atom.is_there(x, m) && (Rc.Atom.is_there(v0, m)))), t))))))

def write.next(d0: Fl.Code, +p: Js.Twin, +h: Fl.Code, +e0: Fl.Code, +a: Fl.Atom, +w: Rc.Wrap, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +b: Fl.Atom, +k: Fl.Atom, +x: Fl.Atom, +v0: Fl.Atom, +d1: Fl.Code, +inv: Kn.Inv(ls, m, ks, e, g), q: {Rc.Mode.near(ls, a, Fl.Code.put{b, k, x, v0, d1, d0}, m) == Some{w} : Maybe<&2, Rc.Wrap>}) -> Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.put{b, k, x, v0, d1, d0}):
  match d0:
    case Fl.Code.op{+o0z, +cz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.put{b, k, x, v0, d1, Fl.Code.op{o0z, cz}}), w, q)
    case Fl.Code.push{+fz, +lz, +cz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.put{b, k, x, v0, d1, Fl.Code.push{fz, lz, cz}}), w, q)
    case Fl.Code.open{+az, +cz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.put{b, k, x, v0, d1, Fl.Code.open{az, cz}}), w, q)
    case Fl.Code.split{+qz, +az, +cz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.put{b, k, x, v0, d1, Fl.Code.split{qz, az, cz}}), w, q)
    case Fl.Code.unpair{+az, +cz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.put{b, k, x, v0, d1, Fl.Code.unpair{az, cz}}), w, q)
    case Fl.Code.pair{+qz, +az, +cz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.put{b, k, x, v0, d1, Fl.Code.pair{qz, az, cz}}), w, q)
    case Fl.Code.data{+az, +cz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.put{b, k, x, v0, d1, Fl.Code.data{az, cz}}), w, q)
    case Fl.Code.rfl{+az, +cz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.put{b, k, x, v0, d1, Fl.Code.rfl{az, cz}}), w, q)
    case Fl.Code.mat{+az, +kz, +cz, +dz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.put{b, k, x, v0, d1, Fl.Code.mat{az, kz, cz, dz}}), w, q)
    case Fl.Code.norm{+az, +cz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.put{b, k, x, v0, d1, Fl.Code.norm{az, cz}}), w, q)
    case Fl.Code.arm{+az, +kz, +n0z, +cz, +oz, +dz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.put{b, k, x, v0, d1, Fl.Code.arm{az, kz, n0z, cz, oz, dz}}), w, q)
    case Fl.Code.more{+az, +cz, +dz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.put{b, k, x, v0, d1, Fl.Code.more{az, cz, dz}}), w, q)
    case Fl.Code.num{+tz, +az, +cz, +dz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.put{b, k, x, v0, d1, Fl.Code.num{tz, az, cz, dz}}), w, q)
    case Fl.Code.test{+rz, +az, +bz, +cz, +dz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.put{b, k, x, v0, d1, Fl.Code.test{rz, az, bz, cz, dz}}), w, q)
    case Fl.Code.len{+a2, +f, +d2}:
      write.goal(p, h, e0, a, w, ls, m, ks, e, g, F, b, k, x, v0, a2, f, d1, d2, inv, wrap.if(Rc.Atom.is(ls, a, b) && (Fl.Atom.is_nil(k) && (Rc.Atom.is(ls, a, a2) && (Rc.Atom.is_there(x, m) && (Rc.Atom.is_there(v0, m))))), Rc.Wrap.start(Some{v0}, b, x, List.length(&2, Maybe<&2, Nat>, ls), f, Rc.Levels.more(ls, 1n, m), 1n+m), w, q))
    case Fl.Code.at{+az, +bz, +b2z, +cz, +dz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.put{b, k, x, v0, d1, Fl.Code.at{az, bz, b2z, cz, dz}}), w, q)
    case Fl.Code.put{+az, +bz, +b2z, +xz, +cz, +dz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.put{b, k, x, v0, d1, Fl.Code.put{az, bz, b2z, xz, cz, dz}}), w, q)
    case Fl.Code.ret{+az}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.put{b, k, x, v0, d1, Fl.Code.ret{az}}), w, q)
    case Fl.Code.eval{+az}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.put{b, k, x, v0, d1, Fl.Code.eval{az}}), w, q)
    case Fl.Code.app{+qz, +az, +bz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.put{b, k, x, v0, d1, Fl.Code.app{qz, az, bz}}), w, q)
    case Fl.Code.apply{+qz, +az, +bz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.put{b, k, x, v0, d1, Fl.Code.apply{qz, az, bz}}), w, q)
    case Fl.Code.jump{+fz, +lz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.put{b, k, x, v0, d1, Fl.Code.jump{fz, lz}}), w, q)
    case Fl.Code.min{+az, +bz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.put{b, k, x, v0, d1, Fl.Code.min{az, bz}}), w, q)
    case Fl.Code.stuck{}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.put{b, k, x, v0, d1, Fl.Code.stuck{}}), w, q)

def near(d: Fl.Code, +p: Js.Twin, +h: Fl.Code, +e0: Fl.Code, +a: Fl.Atom, +w: Rc.Wrap, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +inv: Kn.Inv(ls, m, ks, e, g), q: {Rc.Mode.near(ls, a, d, m) == Some{w} : Maybe<&2, Rc.Wrap>}) -> Goal(p, h, e0, a, w, ls, m, ks, e, g, F, d):
  match d:
    case Fl.Code.op{+o0z, +cz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.op{o0z, cz}), w, q)
    case Fl.Code.push{+fz, +lz, +cz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.push{fz, lz, cz}), w, q)
    case Fl.Code.open{+az, +cz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.open{az, cz}), w, q)
    case Fl.Code.split{+qz, +az, +cz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.split{qz, az, cz}), w, q)
    case Fl.Code.unpair{+az, +cz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.unpair{az, cz}), w, q)
    case Fl.Code.pair{+qz, +az, +cz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.pair{qz, az, cz}), w, q)
    case Fl.Code.data{+az, +cz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.data{az, cz}), w, q)
    case Fl.Code.rfl{+az, +cz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.rfl{az, cz}), w, q)
    case Fl.Code.mat{+az, +kz, +cz, +dz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.mat{az, kz, cz, dz}), w, q)
    case Fl.Code.norm{+az, +cz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.norm{az, cz}), w, q)
    case Fl.Code.arm{+az, +kz, +n0z, +cz, +oz, +dz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.arm{az, kz, n0z, cz, oz, dz}), w, q)
    case Fl.Code.more{+az, +cz, +dz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.more{az, cz, dz}), w, q)
    case Fl.Code.num{+tz, +az, +cz, +dz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.num{tz, az, cz, dz}), w, q)
    case Fl.Code.test{+rz, +az, +bz, +cz, +dz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.test{rz, az, bz, cz, dz}), w, q)
    case Fl.Code.len{+az, +cz, +dz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.len{az, cz, dz}), w, q)
    case Fl.Code.at{+b, +k, +x, +d1, +d0}:
      read.next(d0, p, h, e0, a, w, ls, m, ks, e, g, F, b, k, x, d1, inv, q)
    case Fl.Code.put{+b, +k, +x, +v0, +d1, +d0}:
      write.next(d0, p, h, e0, a, w, ls, m, ks, e, g, F, b, k, x, v0, d1, inv, q)
    case Fl.Code.ret{+az}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.ret{az}), w, q)
    case Fl.Code.eval{+az}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.eval{az}), w, q)
    case Fl.Code.app{+qz, +az, +bz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.app{qz, az, bz}), w, q)
    case Fl.Code.apply{+qz, +az, +bz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.apply{qz, az, bz}), w, q)
    case Fl.Code.jump{+fz, +lz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.jump{fz, lz}), w, q)
    case Fl.Code.min{+az, +bz}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.min{az, bz}), w, q)
    case Fl.Code.stuck{}:
      K.none.some(Rc.Wrap, Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.stuck{}), w, q)
