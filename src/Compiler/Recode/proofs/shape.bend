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

def near(d: Fl.Code, -G: Fl.Code -> Type, +ls: Rc.Levels(), +a: Fl.Atom, +m: Nat, +w: Rc.Wrap, q: {Rc.Mode.near(ls, a, d, m) == Some{w} : Maybe<&2, Rc.Wrap>}, kr: @+b: Fl.Atom -> @+k: Fl.Atom -> @+x: Fl.Atom -> @+d1: Fl.Code -> @+a2: Fl.Atom -> @+f: Fl.Code -> @+d2: Fl.Code -> @+t: Q.T(Rc.Atom.is(ls, a, b) && (Fl.Atom.is_nil(k) && (Rc.Atom.is(ls, a, a2) && (Rc.Atom.is_there(x, m))))) -> @+u: {Rc.Wrap.start(None{}, b, x, List.length(&2, Maybe<&2, Nat>, ls), f, Rc.Levels.more(ls, 1n, m), 1n+m) == w : Rc.Wrap} -> G(Fl.Code.at{b, k, x, d1, Fl.Code.len{a2, f, d2}}), kw: @+b: Fl.Atom -> @+k: Fl.Atom -> @+x: Fl.Atom -> @+v0: Fl.Atom -> @+d1: Fl.Code -> @+a2: Fl.Atom -> @+f: Fl.Code -> @+d2: Fl.Code -> @+t: Q.T(Rc.Atom.is(ls, a, b) && (Fl.Atom.is_nil(k) && (Rc.Atom.is(ls, a, a2) && (Rc.Atom.is_there(x, m) && (Rc.Atom.is_there(v0, m)))))) -> @+u: {Rc.Wrap.start(Some{v0}, b, x, List.length(&2, Maybe<&2, Nat>, ls), f, Rc.Levels.more(ls, 1n, m), 1n+m) == w : Rc.Wrap} -> G(Fl.Code.put{b, k, x, v0, d1, Fl.Code.len{a2, f, d2}})) -> G(d):
  match d:
    case Fl.Code.op{+o0z, +cz}:
      K.none.some(Rc.Wrap, G(d), w, q)
    case Fl.Code.push{+fz, +lz, +cz}:
      K.none.some(Rc.Wrap, G(d), w, q)
    case Fl.Code.open{+az, +cz}:
      K.none.some(Rc.Wrap, G(d), w, q)
    case Fl.Code.split{+qz, +az, +cz}:
      K.none.some(Rc.Wrap, G(d), w, q)
    case Fl.Code.unpair{+az, +cz}:
      K.none.some(Rc.Wrap, G(d), w, q)
    case Fl.Code.pair{+qz, +az, +cz}:
      K.none.some(Rc.Wrap, G(d), w, q)
    case Fl.Code.data{+az, +cz}:
      K.none.some(Rc.Wrap, G(d), w, q)
    case Fl.Code.rfl{+az, +cz}:
      K.none.some(Rc.Wrap, G(d), w, q)
    case Fl.Code.mat{+az, +kz, +cz, +dz}:
      K.none.some(Rc.Wrap, G(d), w, q)
    case Fl.Code.norm{+az, +cz}:
      K.none.some(Rc.Wrap, G(d), w, q)
    case Fl.Code.arm{+az, +kz, +n0z, +cz, +oz, +dz}:
      K.none.some(Rc.Wrap, G(d), w, q)
    case Fl.Code.more{+az, +cz, +dz}:
      K.none.some(Rc.Wrap, G(d), w, q)
    case Fl.Code.num{+tz, +az, +cz, +dz}:
      K.none.some(Rc.Wrap, G(d), w, q)
    case Fl.Code.test{+rz, +az, +bz, +cz, +dz}:
      K.none.some(Rc.Wrap, G(d), w, q)
    case Fl.Code.len{+az, +cz, +dz}:
      K.none.some(Rc.Wrap, G(d), w, q)
    case Fl.Code.at{+b, +k, +x, +d1, +d0}:
      match d0:
        case Fl.Code.op{+o0z2, +cz2}:
          K.none.some(Rc.Wrap, G(Fl.Code.at{b, k, x, d1, d0}), w, q)
        case Fl.Code.push{+fz2, +lz2, +cz2}:
          K.none.some(Rc.Wrap, G(Fl.Code.at{b, k, x, d1, d0}), w, q)
        case Fl.Code.open{+az2, +cz2}:
          K.none.some(Rc.Wrap, G(Fl.Code.at{b, k, x, d1, d0}), w, q)
        case Fl.Code.split{+qz2, +az2, +cz2}:
          K.none.some(Rc.Wrap, G(Fl.Code.at{b, k, x, d1, d0}), w, q)
        case Fl.Code.unpair{+az2, +cz2}:
          K.none.some(Rc.Wrap, G(Fl.Code.at{b, k, x, d1, d0}), w, q)
        case Fl.Code.pair{+qz2, +az2, +cz2}:
          K.none.some(Rc.Wrap, G(Fl.Code.at{b, k, x, d1, d0}), w, q)
        case Fl.Code.data{+az2, +cz2}:
          K.none.some(Rc.Wrap, G(Fl.Code.at{b, k, x, d1, d0}), w, q)
        case Fl.Code.rfl{+az2, +cz2}:
          K.none.some(Rc.Wrap, G(Fl.Code.at{b, k, x, d1, d0}), w, q)
        case Fl.Code.mat{+az2, +kz2, +cz2, +dz2}:
          K.none.some(Rc.Wrap, G(Fl.Code.at{b, k, x, d1, d0}), w, q)
        case Fl.Code.norm{+az2, +cz2}:
          K.none.some(Rc.Wrap, G(Fl.Code.at{b, k, x, d1, d0}), w, q)
        case Fl.Code.arm{+az2, +kz2, +n0z2, +cz2, +oz2, +dz2}:
          K.none.some(Rc.Wrap, G(Fl.Code.at{b, k, x, d1, d0}), w, q)
        case Fl.Code.more{+az2, +cz2, +dz2}:
          K.none.some(Rc.Wrap, G(Fl.Code.at{b, k, x, d1, d0}), w, q)
        case Fl.Code.num{+tz2, +az2, +cz2, +dz2}:
          K.none.some(Rc.Wrap, G(Fl.Code.at{b, k, x, d1, d0}), w, q)
        case Fl.Code.test{+rz2, +az2, +bz2, +cz2, +dz2}:
          K.none.some(Rc.Wrap, G(Fl.Code.at{b, k, x, d1, d0}), w, q)
        case Fl.Code.len{+a22, +f2, +d22}:
          {\{Tuple: +t2 => u2 => kr(b, k, x, d1, a22, f2, d22, t2, u2); \{}} : @r2: K.P2(Q.T(Rc.Atom.is(ls, a, b) && (Fl.Atom.is_nil(k) && (Rc.Atom.is(ls, a, a22) && (Rc.Atom.is_there(x, m))))), {Rc.Wrap.start(None{}, b, x, List.length(&2, Maybe<&2, Nat>, ls), f2, Rc.Levels.more(ls, 1n, m), 1n+m) == w : Rc.Wrap}) -> G(Fl.Code.at{b, k, x, d1, Fl.Code.len{a22, f2, d22}})}(Pk.wrap.if(Rc.Atom.is(ls, a, b) && (Fl.Atom.is_nil(k) && (Rc.Atom.is(ls, a, a22) && (Rc.Atom.is_there(x, m)))), Rc.Wrap.start(None{}, b, x, List.length(&2, Maybe<&2, Nat>, ls), f2, Rc.Levels.more(ls, 1n, m), 1n+m), w, q))
        case Fl.Code.at{+az2, +bz2, +b2z, +cz2, +dz2}:
          K.none.some(Rc.Wrap, G(Fl.Code.at{b, k, x, d1, d0}), w, q)
        case Fl.Code.put{+az2, +bz2, +b2z, +xz, +cz2, +dz2}:
          K.none.some(Rc.Wrap, G(Fl.Code.at{b, k, x, d1, d0}), w, q)
        case Fl.Code.ret{+az2}:
          K.none.some(Rc.Wrap, G(Fl.Code.at{b, k, x, d1, d0}), w, q)
        case Fl.Code.eval{+az2}:
          K.none.some(Rc.Wrap, G(Fl.Code.at{b, k, x, d1, d0}), w, q)
        case Fl.Code.app{+qz2, +az2, +bz2}:
          K.none.some(Rc.Wrap, G(Fl.Code.at{b, k, x, d1, d0}), w, q)
        case Fl.Code.apply{+qz2, +az2, +bz2}:
          K.none.some(Rc.Wrap, G(Fl.Code.at{b, k, x, d1, d0}), w, q)
        case Fl.Code.jump{+fz2, +lz2}:
          K.none.some(Rc.Wrap, G(Fl.Code.at{b, k, x, d1, d0}), w, q)
        case Fl.Code.min{+az2, +bz2}:
          K.none.some(Rc.Wrap, G(Fl.Code.at{b, k, x, d1, d0}), w, q)
        case Fl.Code.stuck{}:
          K.none.some(Rc.Wrap, G(Fl.Code.at{b, k, x, d1, d0}), w, q)
    case Fl.Code.put{+b, +k, +x, +v0, +d1, +d0}:
      match d0:
        case Fl.Code.op{+o0z3, +cz3}:
          K.none.some(Rc.Wrap, G(Fl.Code.put{b, k, x, v0, d1, d0}), w, q)
        case Fl.Code.push{+fz3, +lz3, +cz3}:
          K.none.some(Rc.Wrap, G(Fl.Code.put{b, k, x, v0, d1, d0}), w, q)
        case Fl.Code.open{+az3, +cz3}:
          K.none.some(Rc.Wrap, G(Fl.Code.put{b, k, x, v0, d1, d0}), w, q)
        case Fl.Code.split{+qz3, +az3, +cz3}:
          K.none.some(Rc.Wrap, G(Fl.Code.put{b, k, x, v0, d1, d0}), w, q)
        case Fl.Code.unpair{+az3, +cz3}:
          K.none.some(Rc.Wrap, G(Fl.Code.put{b, k, x, v0, d1, d0}), w, q)
        case Fl.Code.pair{+qz3, +az3, +cz3}:
          K.none.some(Rc.Wrap, G(Fl.Code.put{b, k, x, v0, d1, d0}), w, q)
        case Fl.Code.data{+az3, +cz3}:
          K.none.some(Rc.Wrap, G(Fl.Code.put{b, k, x, v0, d1, d0}), w, q)
        case Fl.Code.rfl{+az3, +cz3}:
          K.none.some(Rc.Wrap, G(Fl.Code.put{b, k, x, v0, d1, d0}), w, q)
        case Fl.Code.mat{+az3, +kz3, +cz3, +dz3}:
          K.none.some(Rc.Wrap, G(Fl.Code.put{b, k, x, v0, d1, d0}), w, q)
        case Fl.Code.norm{+az3, +cz3}:
          K.none.some(Rc.Wrap, G(Fl.Code.put{b, k, x, v0, d1, d0}), w, q)
        case Fl.Code.arm{+az3, +kz3, +n0z3, +cz3, +oz3, +dz3}:
          K.none.some(Rc.Wrap, G(Fl.Code.put{b, k, x, v0, d1, d0}), w, q)
        case Fl.Code.more{+az3, +cz3, +dz3}:
          K.none.some(Rc.Wrap, G(Fl.Code.put{b, k, x, v0, d1, d0}), w, q)
        case Fl.Code.num{+tz3, +az3, +cz3, +dz3}:
          K.none.some(Rc.Wrap, G(Fl.Code.put{b, k, x, v0, d1, d0}), w, q)
        case Fl.Code.test{+rz3, +az3, +bz3, +cz3, +dz3}:
          K.none.some(Rc.Wrap, G(Fl.Code.put{b, k, x, v0, d1, d0}), w, q)
        case Fl.Code.len{+a23, +f3, +d23}:
          {\{Tuple: +t22 => u22 => kw(b, k, x, v0, d1, a23, f3, d23, t22, u22); \{}} : @r22: K.P2(Q.T(Rc.Atom.is(ls, a, b) && (Fl.Atom.is_nil(k) && (Rc.Atom.is(ls, a, a23) && (Rc.Atom.is_there(x, m) && (Rc.Atom.is_there(v0, m)))))), {Rc.Wrap.start(Some{v0}, b, x, List.length(&2, Maybe<&2, Nat>, ls), f3, Rc.Levels.more(ls, 1n, m), 1n+m) == w : Rc.Wrap}) -> G(Fl.Code.put{b, k, x, v0, d1, Fl.Code.len{a23, f3, d23}})}(Pk.wrap.if(Rc.Atom.is(ls, a, b) && (Fl.Atom.is_nil(k) && (Rc.Atom.is(ls, a, a23) && (Rc.Atom.is_there(x, m) && (Rc.Atom.is_there(v0, m))))), Rc.Wrap.start(Some{v0}, b, x, List.length(&2, Maybe<&2, Nat>, ls), f3, Rc.Levels.more(ls, 1n, m), 1n+m), w, q))
        case Fl.Code.at{+az3, +bz3, +b2z2, +cz3, +dz3}:
          K.none.some(Rc.Wrap, G(Fl.Code.put{b, k, x, v0, d1, d0}), w, q)
        case Fl.Code.put{+az3, +bz3, +b2z2, +xz2, +cz3, +dz3}:
          K.none.some(Rc.Wrap, G(Fl.Code.put{b, k, x, v0, d1, d0}), w, q)
        case Fl.Code.ret{+az3}:
          K.none.some(Rc.Wrap, G(Fl.Code.put{b, k, x, v0, d1, d0}), w, q)
        case Fl.Code.eval{+az3}:
          K.none.some(Rc.Wrap, G(Fl.Code.put{b, k, x, v0, d1, d0}), w, q)
        case Fl.Code.app{+qz3, +az3, +bz3}:
          K.none.some(Rc.Wrap, G(Fl.Code.put{b, k, x, v0, d1, d0}), w, q)
        case Fl.Code.apply{+qz3, +az3, +bz3}:
          K.none.some(Rc.Wrap, G(Fl.Code.put{b, k, x, v0, d1, d0}), w, q)
        case Fl.Code.jump{+fz3, +lz3}:
          K.none.some(Rc.Wrap, G(Fl.Code.put{b, k, x, v0, d1, d0}), w, q)
        case Fl.Code.min{+az3, +bz3}:
          K.none.some(Rc.Wrap, G(Fl.Code.put{b, k, x, v0, d1, d0}), w, q)
        case Fl.Code.stuck{}:
          K.none.some(Rc.Wrap, G(Fl.Code.put{b, k, x, v0, d1, d0}), w, q)
    case Fl.Code.ret{+az}:
      K.none.some(Rc.Wrap, G(d), w, q)
    case Fl.Code.eval{+az}:
      K.none.some(Rc.Wrap, G(d), w, q)
    case Fl.Code.app{+qz, +az, +bz}:
      K.none.some(Rc.Wrap, G(d), w, q)
    case Fl.Code.apply{+qz, +az, +bz}:
      K.none.some(Rc.Wrap, G(d), w, q)
    case Fl.Code.jump{+fz, +lz}:
      K.none.some(Rc.Wrap, G(d), w, q)
    case Fl.Code.min{+az, +bz}:
      K.none.some(Rc.Wrap, G(d), w, q)
    case Fl.Code.stuck{}:
      K.none.some(Rc.Wrap, G(d), w, q)
