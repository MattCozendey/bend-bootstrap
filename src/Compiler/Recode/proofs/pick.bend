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
  Is.by.m(14n, 14n, Rc.Wrap, d0, z => Rc.Mode.near(ls, a, Fl.Code.at{b, k, x, d1, z}, m), w, z => Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.at{b, k, x, d1, z}), q, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => _ => {==}, _ => _ => _ => _ => _ => {==}, +a2 => +f => +d2 => q0 => read.goal(p, h, e0, a, w, ls, m, ks, e, g, F, b, k, x, a2, f, d1, d2, inv, wrap.if(Rc.Atom.is(ls, a, b) && (Fl.Atom.is_nil(k) && (Rc.Atom.is(ls, a, a2) && (Rc.Atom.is_there(x, m)))), Rc.Wrap.start(None{}, b, x, List.length(&2, Maybe<&2, Nat>, ls), f, Rc.Levels.more(ls, 1n, m), 1n+m), w, q0)), _ => _ => _ => _ => _ => {==}, _ => _ => _ => _ => _ => _ => {==}, _ => {==}, _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, {==})

def write.vals(+p: Js.Twin, +h: Fl.Code, +e0: Fl.Code, +a: Fl.Atom, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +b: Fl.Atom, +k: Fl.Atom, +x: Fl.Atom, +v0: Fl.Atom, +a2: Fl.Atom, +f: Fl.Code, +d1: Fl.Code, +d2: Fl.Code, +inv: Kn.Inv(ls, m, ks, e, g), ihh: Sa.Ih(p, h), ihe: Sa.Ih(p, e0), +h1: Q.T(Rc.Same.code(h, Rc.Mode.wrap{Rc.Wrap.start(Some{v0}, b, x, List.length(&2, Maybe<&2, Nat>, ls), f, Rc.Levels.more(ls, 1n, m), 1n+m)}, d1, Rc.Levels.add(ls, None{}), m, ks)), +h2: Q.T(Rc.Same.code(e0, Rc.Mode.same{}, d2, ls, m, ks)), +t: Q.T(Rc.Atom.is(ls, a, b) && (Fl.Atom.is_nil(k) && (Rc.Atom.is(ls, a, a2) && (Rc.Atom.is_there(x, m) && (Rc.Atom.is_there(v0, m)))))), +ba2: Kn.Both(e, a, g, a2), ba: Kn.Both(e, a, g, b), hx: Hp.Ex(Fl.Val, +X => Sa.Is(g, x, X)), hv: Hp.Ex(Fl.Val, +V => Sa.Is(g, v0, V))) -> Rn.Seg(p, St.At(Fl.Code.len{a, h, e0}, e, F), St.At(Fl.Code.put{b, k, x, v0, d1, Fl.Code.len{a2, f, d2}}, g, F)):
  match ba hx hv:
    case Tuple{+A, Tuple{+ea, gb}} Tuple{+X, hx0} Tuple{+V, hv0}:
      Nr.write(p, h, e0, ihh, ihe, a, b, k, x, v0, a2, f, d1, d2, ls, m, ks, e, g, F, inv, A, X, V, gb, K.and.l(Fl.Atom.is_nil(k), Rc.Atom.is(ls, a, a2) && (Rc.Atom.is_there(x, m) && (Rc.Atom.is_there(v0, m))), K.and.r(Rc.Atom.is(ls, a, b), Fl.Atom.is_nil(k) && (Rc.Atom.is(ls, a, a2) && (Rc.Atom.is_there(x, m) && (Rc.Atom.is_there(v0, m)))), t)), hx0, hv0, Kn.both.of(a, a2, e, g, A, ba2, ea), ea, h1, h2)

def write.goal(+p: Js.Twin, +h: Fl.Code, +e0: Fl.Code, +a: Fl.Atom, +w: Rc.Wrap, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +b: Fl.Atom, +k: Fl.Atom, +x: Fl.Atom, +v0: Fl.Atom, +a2: Fl.Atom, +f: Fl.Code, +d1: Fl.Code, +d2: Fl.Code, +inv: Kn.Inv(ls, m, ks, e, g), r: K.P2(Q.T(Rc.Atom.is(ls, a, b) && (Fl.Atom.is_nil(k) && (Rc.Atom.is(ls, a, a2) && (Rc.Atom.is_there(x, m) && (Rc.Atom.is_there(v0, m)))))), {Rc.Wrap.start(Some{v0}, b, x, List.length(&2, Maybe<&2, Nat>, ls), f, Rc.Levels.more(ls, 1n, m), 1n+m) == w : Rc.Wrap})) -> Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.put{b, k, x, v0, d1, Fl.Code.len{a2, f, d2}}):
  match r:
    case Tuple{+t, qw}:
      ihh => ihe => h1 => h2 => write.vals(p, h, e0, a, ls, m, ks, e, g, F, b, k, x, v0, a2, f, d1, d2, inv, ihh, ihe, (%Equal.sym(Rc.Wrap, Rc.Wrap.start(Some{v0}, b, x, List.length(&2, Maybe<&2, Nat>, ls), f, Rc.Levels.more(ls, 1n, m), 1n+m), w, qw) : Q.T(Rc.Same.code(h, Rc.Mode.wrap{_}, d1, Rc.Levels.add(ls, None{}), m, ks)); h1), h2, t, Kn.atom(ls, a, a2, e, g, Kn.inv.ls(ls, m, ks, e, g, inv), K.and.l(Rc.Atom.is(ls, a, a2), Rc.Atom.is_there(x, m) && (Rc.Atom.is_there(v0, m)), K.and.r(Fl.Atom.is_nil(k), Rc.Atom.is(ls, a, a2) && (Rc.Atom.is_there(x, m) && (Rc.Atom.is_there(v0, m))), K.and.r(Rc.Atom.is(ls, a, b), Fl.Atom.is_nil(k) && (Rc.Atom.is(ls, a, a2) && (Rc.Atom.is_there(x, m) && (Rc.Atom.is_there(v0, m)))), t)))), Kn.atom(ls, a, b, e, g, Kn.inv.ls(ls, m, ks, e, g, inv), K.and.l(Rc.Atom.is(ls, a, b), Fl.Atom.is_nil(k) && (Rc.Atom.is(ls, a, a2) && (Rc.Atom.is_there(x, m) && (Rc.Atom.is_there(v0, m)))), t)), Nr.there(x, g, m, Kn.inv.len(ls, m, ks, e, g, inv), K.and.l(Rc.Atom.is_there(x, m), Rc.Atom.is_there(v0, m), K.and.r(Rc.Atom.is(ls, a, a2), Rc.Atom.is_there(x, m) && (Rc.Atom.is_there(v0, m)), K.and.r(Fl.Atom.is_nil(k), Rc.Atom.is(ls, a, a2) && (Rc.Atom.is_there(x, m) && (Rc.Atom.is_there(v0, m))), K.and.r(Rc.Atom.is(ls, a, b), Fl.Atom.is_nil(k) && (Rc.Atom.is(ls, a, a2) && (Rc.Atom.is_there(x, m) && (Rc.Atom.is_there(v0, m)))), t))))), Nr.there(v0, g, m, Kn.inv.len(ls, m, ks, e, g, inv), K.and.r(Rc.Atom.is_there(x, m), Rc.Atom.is_there(v0, m), K.and.r(Rc.Atom.is(ls, a, a2), Rc.Atom.is_there(x, m) && (Rc.Atom.is_there(v0, m)), K.and.r(Fl.Atom.is_nil(k), Rc.Atom.is(ls, a, a2) && (Rc.Atom.is_there(x, m) && (Rc.Atom.is_there(v0, m))), K.and.r(Rc.Atom.is(ls, a, b), Fl.Atom.is_nil(k) && (Rc.Atom.is(ls, a, a2) && (Rc.Atom.is_there(x, m) && (Rc.Atom.is_there(v0, m)))), t))))))

def write.next(d0: Fl.Code, +p: Js.Twin, +h: Fl.Code, +e0: Fl.Code, +a: Fl.Atom, +w: Rc.Wrap, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +b: Fl.Atom, +k: Fl.Atom, +x: Fl.Atom, +v0: Fl.Atom, +d1: Fl.Code, +inv: Kn.Inv(ls, m, ks, e, g), q: {Rc.Mode.near(ls, a, Fl.Code.put{b, k, x, v0, d1, d0}, m) == Some{w} : Maybe<&2, Rc.Wrap>}) -> Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.put{b, k, x, v0, d1, d0}):
  Is.by.m(14n, 14n, Rc.Wrap, d0, z => Rc.Mode.near(ls, a, Fl.Code.put{b, k, x, v0, d1, z}, m), w, z => Goal(p, h, e0, a, w, ls, m, ks, e, g, F, Fl.Code.put{b, k, x, v0, d1, z}), q, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => _ => {==}, _ => _ => _ => _ => _ => {==}, +a2 => +f => +d2 => q0 => write.goal(p, h, e0, a, w, ls, m, ks, e, g, F, b, k, x, v0, a2, f, d1, d2, inv, wrap.if(Rc.Atom.is(ls, a, b) && (Fl.Atom.is_nil(k) && (Rc.Atom.is(ls, a, a2) && (Rc.Atom.is_there(x, m) && (Rc.Atom.is_there(v0, m))))), Rc.Wrap.start(Some{v0}, b, x, List.length(&2, Maybe<&2, Nat>, ls), f, Rc.Levels.more(ls, 1n, m), 1n+m), w, q0)), _ => _ => _ => _ => _ => {==}, _ => _ => _ => _ => _ => _ => {==}, _ => {==}, _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, {==})

def near(d: Fl.Code, +p: Js.Twin, +h: Fl.Code, +e0: Fl.Code, +a: Fl.Atom, +w: Rc.Wrap, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +inv: Kn.Inv(ls, m, ks, e, g), q: {Rc.Mode.near(ls, a, d, m) == Some{w} : Maybe<&2, Rc.Wrap>}) -> Goal(p, h, e0, a, w, ls, m, ks, e, g, F, d):
  Is.by.m(15n, 16n, Rc.Wrap, d, z => Rc.Mode.near(ls, a, z, m), w, z => Goal(p, h, e0, a, w, ls, m, ks, e, g, F, z), q, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => _ => {==}, _ => _ => _ => _ => _ => {==}, _ => _ => _ => {==}, +b => +k => +x => +d1 => +d0 => q0 => read.next(d0, p, h, e0, a, w, ls, m, ks, e, g, F, b, k, x, d1, inv, q0), +b => +k => +x => +v0 => +d1 => +d0 => q0 => write.next(d0, p, h, e0, a, w, ls, m, ks, e, g, F, b, k, x, v0, d1, inv, q0), _ => {==}, _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, {==})
