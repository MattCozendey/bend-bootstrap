# recode: the two shapes of the code that gets the element before the size
# =======================================================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Select/proofs/join_sym.bend as Y
import ../impl.bend as Rc
import ./eq.bend as Q
import ./pick.bend as Pk

def read.of(-G: Fl.Code -> Type, +ls: Rc.Levels(), +a: Fl.Atom, +m: Nat, +w: Rc.Wrap, +b: Fl.Atom, +k: Fl.Atom, +x: Fl.Atom, +d1: Fl.Code, +a2: Fl.Atom, +f: Fl.Code, +d2: Fl.Code, r: K.P2(Q.T(Rc.Atom.is(ls, a, b) && (Fl.Atom.is_nil(k) && (Rc.Atom.is(ls, a, a2) && (Rc.Atom.is_there(x, m))))), {Rc.Wrap.start(None{}, b, x, List.length(&2, Maybe<&2, Nat>, ls), f, Rc.Levels.more(ls, 1n, m), 1n+m) == w : Rc.Wrap}), k0: @+b: Fl.Atom -> @+k: Fl.Atom -> @+x: Fl.Atom -> @+d1: Fl.Code -> @+a2: Fl.Atom -> @+f: Fl.Code -> @+d2: Fl.Code -> @+t: Q.T(Rc.Atom.is(ls, a, b) && (Fl.Atom.is_nil(k) && (Rc.Atom.is(ls, a, a2) && (Rc.Atom.is_there(x, m))))) -> @+u: {Rc.Wrap.start(None{}, b, x, List.length(&2, Maybe<&2, Nat>, ls), f, Rc.Levels.more(ls, 1n, m), 1n+m) == w : Rc.Wrap} -> G(Fl.Code.at{b, k, x, d1, Fl.Code.len{a2, f, d2}})) -> G(Fl.Code.at{b, k, x, d1, Fl.Code.len{a2, f, d2}}):
  match r:
    case Tuple{+t, u}:
      k0(b, k, x, d1, a2, f, d2, t, u)

def read(d0: Fl.Code, -G: Fl.Code -> Type, +ls: Rc.Levels(), +a: Fl.Atom, +m: Nat, +w: Rc.Wrap, +b: Fl.Atom, +k: Fl.Atom, +x: Fl.Atom, +d1: Fl.Code, q: {Rc.Mode.near(ls, a, Fl.Code.at{b, k, x, d1, d0}, m) == Some{w} : Maybe<&2, Rc.Wrap>}, k0: @+b: Fl.Atom -> @+k: Fl.Atom -> @+x: Fl.Atom -> @+d1: Fl.Code -> @+a2: Fl.Atom -> @+f: Fl.Code -> @+d2: Fl.Code -> @+t: Q.T(Rc.Atom.is(ls, a, b) && (Fl.Atom.is_nil(k) && (Rc.Atom.is(ls, a, a2) && (Rc.Atom.is_there(x, m))))) -> @+u: {Rc.Wrap.start(None{}, b, x, List.length(&2, Maybe<&2, Nat>, ls), f, Rc.Levels.more(ls, 1n, m), 1n+m) == w : Rc.Wrap} -> G(Fl.Code.at{b, k, x, d1, Fl.Code.len{a2, f, d2}})) -> G(Fl.Code.at{b, k, x, d1, d0}):
  match d0:
    case Fl.Code.op{+o0z, +cz}:
      K.none.some(Rc.Wrap, G(Fl.Code.at{b, k, x, d1, Fl.Code.op{o0z, cz}}), w, q)
    case Fl.Code.push{+fz, +lz, +cz}:
      K.none.some(Rc.Wrap, G(Fl.Code.at{b, k, x, d1, Fl.Code.push{fz, lz, cz}}), w, q)
    case Fl.Code.open{+az, +cz}:
      K.none.some(Rc.Wrap, G(Fl.Code.at{b, k, x, d1, Fl.Code.open{az, cz}}), w, q)
    case Fl.Code.split{+qz, +az, +cz}:
      K.none.some(Rc.Wrap, G(Fl.Code.at{b, k, x, d1, Fl.Code.split{qz, az, cz}}), w, q)
    case Fl.Code.unpair{+az, +cz}:
      K.none.some(Rc.Wrap, G(Fl.Code.at{b, k, x, d1, Fl.Code.unpair{az, cz}}), w, q)
    case Fl.Code.pair{+qz, +az, +cz}:
      K.none.some(Rc.Wrap, G(Fl.Code.at{b, k, x, d1, Fl.Code.pair{qz, az, cz}}), w, q)
    case Fl.Code.data{+az, +cz}:
      K.none.some(Rc.Wrap, G(Fl.Code.at{b, k, x, d1, Fl.Code.data{az, cz}}), w, q)
    case Fl.Code.rfl{+az, +cz}:
      K.none.some(Rc.Wrap, G(Fl.Code.at{b, k, x, d1, Fl.Code.rfl{az, cz}}), w, q)
    case Fl.Code.mat{+az, +kz, +cz, +dz}:
      K.none.some(Rc.Wrap, G(Fl.Code.at{b, k, x, d1, Fl.Code.mat{az, kz, cz, dz}}), w, q)
    case Fl.Code.norm{+az, +cz}:
      K.none.some(Rc.Wrap, G(Fl.Code.at{b, k, x, d1, Fl.Code.norm{az, cz}}), w, q)
    case Fl.Code.arm{+az, +kz, +n0z, +cz, +oz, +dz}:
      K.none.some(Rc.Wrap, G(Fl.Code.at{b, k, x, d1, Fl.Code.arm{az, kz, n0z, cz, oz, dz}}), w, q)
    case Fl.Code.more{+az, +cz, +dz}:
      K.none.some(Rc.Wrap, G(Fl.Code.at{b, k, x, d1, Fl.Code.more{az, cz, dz}}), w, q)
    case Fl.Code.num{+tz, +az, +cz, +dz}:
      K.none.some(Rc.Wrap, G(Fl.Code.at{b, k, x, d1, Fl.Code.num{tz, az, cz, dz}}), w, q)
    case Fl.Code.test{+rz, +az, +bz, +cz, +dz}:
      K.none.some(Rc.Wrap, G(Fl.Code.at{b, k, x, d1, Fl.Code.test{rz, az, bz, cz, dz}}), w, q)
    case Fl.Code.len{+a2, +f, +d2}:
      read.of(G, ls, a, m, w, b, k, x, d1, a2, f, d2, Pk.wrap.if(Rc.Atom.is(ls, a, b) && (Fl.Atom.is_nil(k) && (Rc.Atom.is(ls, a, a2) && (Rc.Atom.is_there(x, m)))), Rc.Wrap.start(None{}, b, x, List.length(&2, Maybe<&2, Nat>, ls), f, Rc.Levels.more(ls, 1n, m), 1n+m), w, q), k0)
    case Fl.Code.at{+az, +bz, +b2z, +cz, +dz}:
      K.none.some(Rc.Wrap, G(Fl.Code.at{b, k, x, d1, Fl.Code.at{az, bz, b2z, cz, dz}}), w, q)
    case Fl.Code.put{+az, +bz, +b2z, +xz, +cz, +dz}:
      K.none.some(Rc.Wrap, G(Fl.Code.at{b, k, x, d1, Fl.Code.put{az, bz, b2z, xz, cz, dz}}), w, q)
    case Fl.Code.ret{+az}:
      K.none.some(Rc.Wrap, G(Fl.Code.at{b, k, x, d1, Fl.Code.ret{az}}), w, q)
    case Fl.Code.eval{+az}:
      K.none.some(Rc.Wrap, G(Fl.Code.at{b, k, x, d1, Fl.Code.eval{az}}), w, q)
    case Fl.Code.app{+qz, +az, +bz}:
      K.none.some(Rc.Wrap, G(Fl.Code.at{b, k, x, d1, Fl.Code.app{qz, az, bz}}), w, q)
    case Fl.Code.apply{+qz, +az, +bz}:
      K.none.some(Rc.Wrap, G(Fl.Code.at{b, k, x, d1, Fl.Code.apply{qz, az, bz}}), w, q)
    case Fl.Code.jump{+fz, +lz}:
      K.none.some(Rc.Wrap, G(Fl.Code.at{b, k, x, d1, Fl.Code.jump{fz, lz}}), w, q)
    case Fl.Code.min{+az, +bz}:
      K.none.some(Rc.Wrap, G(Fl.Code.at{b, k, x, d1, Fl.Code.min{az, bz}}), w, q)
    case Fl.Code.stuck{}:
      K.none.some(Rc.Wrap, G(Fl.Code.at{b, k, x, d1, Fl.Code.stuck{}}), w, q)

def write.of(-G: Fl.Code -> Type, +ls: Rc.Levels(), +a: Fl.Atom, +m: Nat, +w: Rc.Wrap, +b: Fl.Atom, +k: Fl.Atom, +x: Fl.Atom, +v0: Fl.Atom, +d1: Fl.Code, +a2: Fl.Atom, +f: Fl.Code, +d2: Fl.Code, r: K.P2(Q.T(Rc.Atom.is(ls, a, b) && (Fl.Atom.is_nil(k) && (Rc.Atom.is(ls, a, a2) && (Rc.Atom.is_there(x, m) && (Rc.Atom.is_there(v0, m)))))), {Rc.Wrap.start(Some{v0}, b, x, List.length(&2, Maybe<&2, Nat>, ls), f, Rc.Levels.more(ls, 1n, m), 1n+m) == w : Rc.Wrap}), k0: @+b: Fl.Atom -> @+k: Fl.Atom -> @+x: Fl.Atom -> @+v0: Fl.Atom -> @+d1: Fl.Code -> @+a2: Fl.Atom -> @+f: Fl.Code -> @+d2: Fl.Code -> @+t: Q.T(Rc.Atom.is(ls, a, b) && (Fl.Atom.is_nil(k) && (Rc.Atom.is(ls, a, a2) && (Rc.Atom.is_there(x, m) && (Rc.Atom.is_there(v0, m)))))) -> @+u: {Rc.Wrap.start(Some{v0}, b, x, List.length(&2, Maybe<&2, Nat>, ls), f, Rc.Levels.more(ls, 1n, m), 1n+m) == w : Rc.Wrap} -> G(Fl.Code.put{b, k, x, v0, d1, Fl.Code.len{a2, f, d2}})) -> G(Fl.Code.put{b, k, x, v0, d1, Fl.Code.len{a2, f, d2}}):
  match r:
    case Tuple{+t, u}:
      k0(b, k, x, v0, d1, a2, f, d2, t, u)

def write(d0: Fl.Code, -G: Fl.Code -> Type, +ls: Rc.Levels(), +a: Fl.Atom, +m: Nat, +w: Rc.Wrap, +b: Fl.Atom, +k: Fl.Atom, +x: Fl.Atom, +v0: Fl.Atom, +d1: Fl.Code, q: {Rc.Mode.near(ls, a, Fl.Code.put{b, k, x, v0, d1, d0}, m) == Some{w} : Maybe<&2, Rc.Wrap>}, k0: @+b: Fl.Atom -> @+k: Fl.Atom -> @+x: Fl.Atom -> @+v0: Fl.Atom -> @+d1: Fl.Code -> @+a2: Fl.Atom -> @+f: Fl.Code -> @+d2: Fl.Code -> @+t: Q.T(Rc.Atom.is(ls, a, b) && (Fl.Atom.is_nil(k) && (Rc.Atom.is(ls, a, a2) && (Rc.Atom.is_there(x, m) && (Rc.Atom.is_there(v0, m)))))) -> @+u: {Rc.Wrap.start(Some{v0}, b, x, List.length(&2, Maybe<&2, Nat>, ls), f, Rc.Levels.more(ls, 1n, m), 1n+m) == w : Rc.Wrap} -> G(Fl.Code.put{b, k, x, v0, d1, Fl.Code.len{a2, f, d2}})) -> G(Fl.Code.put{b, k, x, v0, d1, d0}):
  match d0:
    case Fl.Code.op{+o0z, +cz}:
      K.none.some(Rc.Wrap, G(Fl.Code.put{b, k, x, v0, d1, Fl.Code.op{o0z, cz}}), w, q)
    case Fl.Code.push{+fz, +lz, +cz}:
      K.none.some(Rc.Wrap, G(Fl.Code.put{b, k, x, v0, d1, Fl.Code.push{fz, lz, cz}}), w, q)
    case Fl.Code.open{+az, +cz}:
      K.none.some(Rc.Wrap, G(Fl.Code.put{b, k, x, v0, d1, Fl.Code.open{az, cz}}), w, q)
    case Fl.Code.split{+qz, +az, +cz}:
      K.none.some(Rc.Wrap, G(Fl.Code.put{b, k, x, v0, d1, Fl.Code.split{qz, az, cz}}), w, q)
    case Fl.Code.unpair{+az, +cz}:
      K.none.some(Rc.Wrap, G(Fl.Code.put{b, k, x, v0, d1, Fl.Code.unpair{az, cz}}), w, q)
    case Fl.Code.pair{+qz, +az, +cz}:
      K.none.some(Rc.Wrap, G(Fl.Code.put{b, k, x, v0, d1, Fl.Code.pair{qz, az, cz}}), w, q)
    case Fl.Code.data{+az, +cz}:
      K.none.some(Rc.Wrap, G(Fl.Code.put{b, k, x, v0, d1, Fl.Code.data{az, cz}}), w, q)
    case Fl.Code.rfl{+az, +cz}:
      K.none.some(Rc.Wrap, G(Fl.Code.put{b, k, x, v0, d1, Fl.Code.rfl{az, cz}}), w, q)
    case Fl.Code.mat{+az, +kz, +cz, +dz}:
      K.none.some(Rc.Wrap, G(Fl.Code.put{b, k, x, v0, d1, Fl.Code.mat{az, kz, cz, dz}}), w, q)
    case Fl.Code.norm{+az, +cz}:
      K.none.some(Rc.Wrap, G(Fl.Code.put{b, k, x, v0, d1, Fl.Code.norm{az, cz}}), w, q)
    case Fl.Code.arm{+az, +kz, +n0z, +cz, +oz, +dz}:
      K.none.some(Rc.Wrap, G(Fl.Code.put{b, k, x, v0, d1, Fl.Code.arm{az, kz, n0z, cz, oz, dz}}), w, q)
    case Fl.Code.more{+az, +cz, +dz}:
      K.none.some(Rc.Wrap, G(Fl.Code.put{b, k, x, v0, d1, Fl.Code.more{az, cz, dz}}), w, q)
    case Fl.Code.num{+tz, +az, +cz, +dz}:
      K.none.some(Rc.Wrap, G(Fl.Code.put{b, k, x, v0, d1, Fl.Code.num{tz, az, cz, dz}}), w, q)
    case Fl.Code.test{+rz, +az, +bz, +cz, +dz}:
      K.none.some(Rc.Wrap, G(Fl.Code.put{b, k, x, v0, d1, Fl.Code.test{rz, az, bz, cz, dz}}), w, q)
    case Fl.Code.len{+a2, +f, +d2}:
      write.of(G, ls, a, m, w, b, k, x, v0, d1, a2, f, d2, Pk.wrap.if(Rc.Atom.is(ls, a, b) && (Fl.Atom.is_nil(k) && (Rc.Atom.is(ls, a, a2) && (Rc.Atom.is_there(x, m) && (Rc.Atom.is_there(v0, m))))), Rc.Wrap.start(Some{v0}, b, x, List.length(&2, Maybe<&2, Nat>, ls), f, Rc.Levels.more(ls, 1n, m), 1n+m), w, q), k0)
    case Fl.Code.at{+az, +bz, +b2z, +cz, +dz}:
      K.none.some(Rc.Wrap, G(Fl.Code.put{b, k, x, v0, d1, Fl.Code.at{az, bz, b2z, cz, dz}}), w, q)
    case Fl.Code.put{+az, +bz, +b2z, +xz, +cz, +dz}:
      K.none.some(Rc.Wrap, G(Fl.Code.put{b, k, x, v0, d1, Fl.Code.put{az, bz, b2z, xz, cz, dz}}), w, q)
    case Fl.Code.ret{+az}:
      K.none.some(Rc.Wrap, G(Fl.Code.put{b, k, x, v0, d1, Fl.Code.ret{az}}), w, q)
    case Fl.Code.eval{+az}:
      K.none.some(Rc.Wrap, G(Fl.Code.put{b, k, x, v0, d1, Fl.Code.eval{az}}), w, q)
    case Fl.Code.app{+qz, +az, +bz}:
      K.none.some(Rc.Wrap, G(Fl.Code.put{b, k, x, v0, d1, Fl.Code.app{qz, az, bz}}), w, q)
    case Fl.Code.apply{+qz, +az, +bz}:
      K.none.some(Rc.Wrap, G(Fl.Code.put{b, k, x, v0, d1, Fl.Code.apply{qz, az, bz}}), w, q)
    case Fl.Code.jump{+fz, +lz}:
      K.none.some(Rc.Wrap, G(Fl.Code.put{b, k, x, v0, d1, Fl.Code.jump{fz, lz}}), w, q)
    case Fl.Code.min{+az, +bz}:
      K.none.some(Rc.Wrap, G(Fl.Code.put{b, k, x, v0, d1, Fl.Code.min{az, bz}}), w, q)
    case Fl.Code.stuck{}:
      K.none.some(Rc.Wrap, G(Fl.Code.put{b, k, x, v0, d1, Fl.Code.stuck{}}), w, q)

def near(d: Fl.Code, -G: Fl.Code -> Type, +ls: Rc.Levels(), +a: Fl.Atom, +m: Nat, +w: Rc.Wrap, q: {Rc.Mode.near(ls, a, d, m) == Some{w} : Maybe<&2, Rc.Wrap>}, kr: @+b: Fl.Atom -> @+k: Fl.Atom -> @+x: Fl.Atom -> @+d1: Fl.Code -> @+a2: Fl.Atom -> @+f: Fl.Code -> @+d2: Fl.Code -> @+t: Q.T(Rc.Atom.is(ls, a, b) && (Fl.Atom.is_nil(k) && (Rc.Atom.is(ls, a, a2) && (Rc.Atom.is_there(x, m))))) -> @+u: {Rc.Wrap.start(None{}, b, x, List.length(&2, Maybe<&2, Nat>, ls), f, Rc.Levels.more(ls, 1n, m), 1n+m) == w : Rc.Wrap} -> G(Fl.Code.at{b, k, x, d1, Fl.Code.len{a2, f, d2}}), kw: @+b: Fl.Atom -> @+k: Fl.Atom -> @+x: Fl.Atom -> @+v0: Fl.Atom -> @+d1: Fl.Code -> @+a2: Fl.Atom -> @+f: Fl.Code -> @+d2: Fl.Code -> @+t: Q.T(Rc.Atom.is(ls, a, b) && (Fl.Atom.is_nil(k) && (Rc.Atom.is(ls, a, a2) && (Rc.Atom.is_there(x, m) && (Rc.Atom.is_there(v0, m)))))) -> @+u: {Rc.Wrap.start(Some{v0}, b, x, List.length(&2, Maybe<&2, Nat>, ls), f, Rc.Levels.more(ls, 1n, m), 1n+m) == w : Rc.Wrap} -> G(Fl.Code.put{b, k, x, v0, d1, Fl.Code.len{a2, f, d2}})) -> G(d):
  match d:
    case Fl.Code.op{+o0z, +cz}:
      K.none.some(Rc.Wrap, G(Fl.Code.op{o0z, cz}), w, q)
    case Fl.Code.push{+fz, +lz, +cz}:
      K.none.some(Rc.Wrap, G(Fl.Code.push{fz, lz, cz}), w, q)
    case Fl.Code.open{+az, +cz}:
      K.none.some(Rc.Wrap, G(Fl.Code.open{az, cz}), w, q)
    case Fl.Code.split{+qz, +az, +cz}:
      K.none.some(Rc.Wrap, G(Fl.Code.split{qz, az, cz}), w, q)
    case Fl.Code.unpair{+az, +cz}:
      K.none.some(Rc.Wrap, G(Fl.Code.unpair{az, cz}), w, q)
    case Fl.Code.pair{+qz, +az, +cz}:
      K.none.some(Rc.Wrap, G(Fl.Code.pair{qz, az, cz}), w, q)
    case Fl.Code.data{+az, +cz}:
      K.none.some(Rc.Wrap, G(Fl.Code.data{az, cz}), w, q)
    case Fl.Code.rfl{+az, +cz}:
      K.none.some(Rc.Wrap, G(Fl.Code.rfl{az, cz}), w, q)
    case Fl.Code.mat{+az, +kz, +cz, +dz}:
      K.none.some(Rc.Wrap, G(Fl.Code.mat{az, kz, cz, dz}), w, q)
    case Fl.Code.norm{+az, +cz}:
      K.none.some(Rc.Wrap, G(Fl.Code.norm{az, cz}), w, q)
    case Fl.Code.arm{+az, +kz, +n0z, +cz, +oz, +dz}:
      K.none.some(Rc.Wrap, G(Fl.Code.arm{az, kz, n0z, cz, oz, dz}), w, q)
    case Fl.Code.more{+az, +cz, +dz}:
      K.none.some(Rc.Wrap, G(Fl.Code.more{az, cz, dz}), w, q)
    case Fl.Code.num{+tz, +az, +cz, +dz}:
      K.none.some(Rc.Wrap, G(Fl.Code.num{tz, az, cz, dz}), w, q)
    case Fl.Code.test{+rz, +az, +bz, +cz, +dz}:
      K.none.some(Rc.Wrap, G(Fl.Code.test{rz, az, bz, cz, dz}), w, q)
    case Fl.Code.len{+az, +cz, +dz}:
      K.none.some(Rc.Wrap, G(Fl.Code.len{az, cz, dz}), w, q)
    case Fl.Code.at{+b, +k, +x, +d1, +d0}:
      read(d0, G, ls, a, m, w, b, k, x, d1, q, kr)
    case Fl.Code.put{+b, +k, +x, +v0, +d1, +d0}:
      write(d0, G, ls, a, m, w, b, k, x, v0, d1, q, kw)
    case Fl.Code.ret{+az}:
      K.none.some(Rc.Wrap, G(Fl.Code.ret{az}), w, q)
    case Fl.Code.eval{+az}:
      K.none.some(Rc.Wrap, G(Fl.Code.eval{az}), w, q)
    case Fl.Code.app{+qz, +az, +bz}:
      K.none.some(Rc.Wrap, G(Fl.Code.app{qz, az, bz}), w, q)
    case Fl.Code.apply{+qz, +az, +bz}:
      K.none.some(Rc.Wrap, G(Fl.Code.apply{qz, az, bz}), w, q)
    case Fl.Code.jump{+fz, +lz}:
      K.none.some(Rc.Wrap, G(Fl.Code.jump{fz, lz}), w, q)
    case Fl.Code.min{+az, +bz}:
      K.none.some(Rc.Wrap, G(Fl.Code.min{az, bz}), w, q)
    case Fl.Code.stuck{}:
      K.none.some(Rc.Wrap, G(Fl.Code.stuck{}), w, q)
