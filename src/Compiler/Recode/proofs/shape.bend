# recode: the two shapes of the code that gets the element before the size
# =======================================================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/proofs/view.bend as V
import ../../Select/proofs/join_sym.bend as Y
import ../impl.bend as Rc
import ./eq.bend as Q
import ./pick.bend as Pk
import ../../../Shared/proofs/nums.bend as Nu

def read.of(-G: Fl.Code -> Type, +ls: Rc.Levels(), +a: Fl.Atom, +m: Nat, +w: Rc.Wrap, +b: Fl.Atom, +k: Fl.Atom, +x: Fl.Atom, +d1: Fl.Code, +a2: Fl.Atom, +f: Fl.Code, +d2: Fl.Code, r: K.P2(Q.T(Rc.Atom.is(ls, a, b) && (Fl.Atom.is_nil(k) && (Rc.Atom.is(ls, a, a2) && (Rc.Atom.is_there(x, m))))), {Rc.Wrap.start(None{}, b, x, List.length(&2, Maybe<&2, Nat>, ls), f, Rc.Levels.more(ls, 1n, m), 1n+m) == w : Rc.Wrap}), k0: @+b: Fl.Atom -> @+k: Fl.Atom -> @+x: Fl.Atom -> @+d1: Fl.Code -> @+a2: Fl.Atom -> @+f: Fl.Code -> @+d2: Fl.Code -> @+t: Q.T(Rc.Atom.is(ls, a, b) && (Fl.Atom.is_nil(k) && (Rc.Atom.is(ls, a, a2) && (Rc.Atom.is_there(x, m))))) -> @+u: {Rc.Wrap.start(None{}, b, x, List.length(&2, Maybe<&2, Nat>, ls), f, Rc.Levels.more(ls, 1n, m), 1n+m) == w : Rc.Wrap} -> G(Fl.Code.at{b, k, x, d1, Fl.Code.len{a2, f, d2}})) -> G(Fl.Code.at{b, k, x, d1, Fl.Code.len{a2, f, d2}}):
  match r:
    case Tuple{+t, u}:
      k0(b, k, x, d1, a2, f, d2, t, u)

def read(d0: Fl.Code, -G: Fl.Code -> Type, +ls: Rc.Levels(), +a: Fl.Atom, +m: Nat, +w: Rc.Wrap, +b: Fl.Atom, +k: Fl.Atom, +x: Fl.Atom, +d1: Fl.Code, q: {Rc.Mode.near(ls, a, Fl.Code.at{b, k, x, d1, d0}, m) == Some{w} : Maybe<&2, Rc.Wrap>}, k0: @+b: Fl.Atom -> @+k: Fl.Atom -> @+x: Fl.Atom -> @+d1: Fl.Code -> @+a2: Fl.Atom -> @+f: Fl.Code -> @+d2: Fl.Code -> @+t: Q.T(Rc.Atom.is(ls, a, b) && (Fl.Atom.is_nil(k) && (Rc.Atom.is(ls, a, a2) && (Rc.Atom.is_there(x, m))))) -> @+u: {Rc.Wrap.start(None{}, b, x, List.length(&2, Maybe<&2, Nat>, ls), f, Rc.Levels.more(ls, 1n, m), 1n+m) == w : Rc.Wrap} -> G(Fl.Code.at{b, k, x, d1, Fl.Code.len{a2, f, d2}})) -> G(Fl.Code.at{b, k, x, d1, d0}):
  V.code.at.m(14n, Rc.Wrap, d0, z => Rc.Mode.near(ls, a, Fl.Code.at{b, k, x, d1, z}, m), w, z => G(Fl.Code.at{b, k, x, d1, z}), q, {==}, +a2 => +f => +d2 => +q0 => read.of(G, ls, a, m, w, b, k, x, d1, a2, f, d2, Pk.wrap.if(Rc.Atom.is(ls, a, b) && (Fl.Atom.is_nil(k) && (Rc.Atom.is(ls, a, a2) && (Rc.Atom.is_there(x, m)))), Rc.Wrap.start(None{}, b, x, List.length(&2, Maybe<&2, Nat>, ls), f, Rc.Levels.more(ls, 1n, m), 1n+m), w, q0), k0))

def write.of(-G: Fl.Code -> Type, +ls: Rc.Levels(), +a: Fl.Atom, +m: Nat, +w: Rc.Wrap, +b: Fl.Atom, +k: Fl.Atom, +x: Fl.Atom, +v0: Fl.Atom, +d1: Fl.Code, +a2: Fl.Atom, +f: Fl.Code, +d2: Fl.Code, r: K.P2(Q.T(Rc.Atom.is(ls, a, b) && (Fl.Atom.is_nil(k) && (Rc.Atom.is(ls, a, a2) && (Rc.Atom.is_there(x, m) && (Rc.Atom.is_there(v0, m)))))), {Rc.Wrap.start(Some{v0}, b, x, List.length(&2, Maybe<&2, Nat>, ls), f, Rc.Levels.more(ls, 1n, m), 1n+m) == w : Rc.Wrap}), k0: @+b: Fl.Atom -> @+k: Fl.Atom -> @+x: Fl.Atom -> @+v0: Fl.Atom -> @+d1: Fl.Code -> @+a2: Fl.Atom -> @+f: Fl.Code -> @+d2: Fl.Code -> @+t: Q.T(Rc.Atom.is(ls, a, b) && (Fl.Atom.is_nil(k) && (Rc.Atom.is(ls, a, a2) && (Rc.Atom.is_there(x, m) && (Rc.Atom.is_there(v0, m)))))) -> @+u: {Rc.Wrap.start(Some{v0}, b, x, List.length(&2, Maybe<&2, Nat>, ls), f, Rc.Levels.more(ls, 1n, m), 1n+m) == w : Rc.Wrap} -> G(Fl.Code.put{b, k, x, v0, d1, Fl.Code.len{a2, f, d2}})) -> G(Fl.Code.put{b, k, x, v0, d1, Fl.Code.len{a2, f, d2}}):
  match r:
    case Tuple{+t, u}:
      k0(b, k, x, v0, d1, a2, f, d2, t, u)

def write(d0: Fl.Code, -G: Fl.Code -> Type, +ls: Rc.Levels(), +a: Fl.Atom, +m: Nat, +w: Rc.Wrap, +b: Fl.Atom, +k: Fl.Atom, +x: Fl.Atom, +v0: Fl.Atom, +d1: Fl.Code, q: {Rc.Mode.near(ls, a, Fl.Code.put{b, k, x, v0, d1, d0}, m) == Some{w} : Maybe<&2, Rc.Wrap>}, k0: @+b: Fl.Atom -> @+k: Fl.Atom -> @+x: Fl.Atom -> @+v0: Fl.Atom -> @+d1: Fl.Code -> @+a2: Fl.Atom -> @+f: Fl.Code -> @+d2: Fl.Code -> @+t: Q.T(Rc.Atom.is(ls, a, b) && (Fl.Atom.is_nil(k) && (Rc.Atom.is(ls, a, a2) && (Rc.Atom.is_there(x, m) && (Rc.Atom.is_there(v0, m)))))) -> @+u: {Rc.Wrap.start(Some{v0}, b, x, List.length(&2, Maybe<&2, Nat>, ls), f, Rc.Levels.more(ls, 1n, m), 1n+m) == w : Rc.Wrap} -> G(Fl.Code.put{b, k, x, v0, d1, Fl.Code.len{a2, f, d2}})) -> G(Fl.Code.put{b, k, x, v0, d1, d0}):
  V.code.at.m(14n, Rc.Wrap, d0, z => Rc.Mode.near(ls, a, Fl.Code.put{b, k, x, v0, d1, z}, m), w, z => G(Fl.Code.put{b, k, x, v0, d1, z}), q, {==}, +a2 => +f => +d2 => +q0 => write.of(G, ls, a, m, w, b, k, x, v0, d1, a2, f, d2, Pk.wrap.if(Rc.Atom.is(ls, a, b) && (Fl.Atom.is_nil(k) && (Rc.Atom.is(ls, a, a2) && (Rc.Atom.is_there(x, m) && (Rc.Atom.is_there(v0, m))))), Rc.Wrap.start(Some{v0}, b, x, List.length(&2, Maybe<&2, Nat>, ls), f, Rc.Levels.more(ls, 1n, m), 1n+m), w, q0), k0))

def near(d: Fl.Code, -G: Fl.Code -> Type, +ls: Rc.Levels(), +a: Fl.Atom, +m: Nat, +w: Rc.Wrap, q: {Rc.Mode.near(ls, a, d, m) == Some{w} : Maybe<&2, Rc.Wrap>}, kr: @+b: Fl.Atom -> @+k: Fl.Atom -> @+x: Fl.Atom -> @+d1: Fl.Code -> @+a2: Fl.Atom -> @+f: Fl.Code -> @+d2: Fl.Code -> @+t: Q.T(Rc.Atom.is(ls, a, b) && (Fl.Atom.is_nil(k) && (Rc.Atom.is(ls, a, a2) && (Rc.Atom.is_there(x, m))))) -> @+u: {Rc.Wrap.start(None{}, b, x, List.length(&2, Maybe<&2, Nat>, ls), f, Rc.Levels.more(ls, 1n, m), 1n+m) == w : Rc.Wrap} -> G(Fl.Code.at{b, k, x, d1, Fl.Code.len{a2, f, d2}}), kw: @+b: Fl.Atom -> @+k: Fl.Atom -> @+x: Fl.Atom -> @+v0: Fl.Atom -> @+d1: Fl.Code -> @+a2: Fl.Atom -> @+f: Fl.Code -> @+d2: Fl.Code -> @+t: Q.T(Rc.Atom.is(ls, a, b) && (Fl.Atom.is_nil(k) && (Rc.Atom.is(ls, a, a2) && (Rc.Atom.is_there(x, m) && (Rc.Atom.is_there(v0, m)))))) -> @+u: {Rc.Wrap.start(Some{v0}, b, x, List.length(&2, Maybe<&2, Nat>, ls), f, Rc.Levels.more(ls, 1n, m), 1n+m) == w : Rc.Wrap} -> G(Fl.Code.put{b, k, x, v0, d1, Fl.Code.len{a2, f, d2}})) -> G(d):
  V.code.at.m2(15n, Nu.n16(), Rc.Wrap, d, z => Rc.Mode.near(ls, a, z, m), w, z => G(z), q, {==}, +b => +k => +x => +d1 => +d0 => +q0 => read(d0, G, ls, a, m, w, b, k, x, d1, q0, kr), +b => +k => +x => +v0 => +d1 => +d0 => +q0 => write(d0, G, ls, a, m, w, b, k, x, v0, d1, q0, kw))
