# recode: the old code from the size of an array to the element
# =============================================================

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
import ../../../Shared/proofs/split.bend as By

# An operation
# ------------

def op(+p: Js.Twin, +o: Fl.Op, +c: Fl.Code, ih: Sa.Ih(p, c), +v: Maybe<&2, Fl.Atom>, +got: Bool, +a: Fl.Atom, +x: Fl.Atom, +n: Nat, +s: Maybe<&2, Nat>, +i: Maybe<&2, Nat>, +l: Nat, +f: Fl.Code, +zs: Rc.Levels(), +z: Nat, +d: Fl.Code, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +t: Fl.Step, +h: Q.T(Rc.Is.op(zs, o, f) && Rc.Same.code(c, Rc.Mode.wrap{Rc.Wrap{v, got, a, x, n, Rc.Wrap.sub(n, s, l, o), Rc.Wrap.and(s, x, ls, i, l, o), 1n+l, Rc.Code.one(f), Rc.Levels.add(zs, Some{z}), 1n+z}}, d, Rc.Levels.add(ls, None{}), m, ks)), w: Sa.Wrapped(Rc.Wrap{v, got, a, x, n, s, i, l, f, zs, z}, d, ls, m, ks, e, g, F, t)) -> Rn.Seg(p, St.At(Fl.Code.op{o, c}, e, F), t):
  match w:
    case Tuple{+q, Tuple{+inv, Tuple{+nw, Tuple{+od, r0}}}}:
      match r0:
        case Inl{+hit}:
          In.op.old(p, o, c, e, F, t, +x1 => +r => ih(Rc.Mode.wrap{Rc.Wrap{v, got, a, x, n, Rc.Wrap.sub(n, s, l, o), Rc.Wrap.and(s, x, ls, i, l, o), 1n+l, Rc.Code.one(f), Rc.Levels.add(zs, Some{z}), 1n+z}}, d, Rc.Levels.add(ls, None{}), m, ks, Fl.Val.snoc(e, x1), g, F, t, K.and.r(Rc.Is.op(zs, o, f), Rc.Same.code(c, Rc.Mode.wrap{Rc.Wrap{v, got, a, x, n, Rc.Wrap.sub(n, s, l, o), Rc.Wrap.and(s, x, ls, i, l, o), 1n+l, Rc.Code.one(f), Rc.Levels.add(zs, Some{z}), 1n+z}}, d, Rc.Levels.add(ls, None{}), m, ks), h), (q, (Kn.inv.old(None{}, x1, ls, m, ks, e, g, inv, Unit{}), (nw, (Nx.old.next(q, o, ls, v, a, x, n, s, i, l, e, g, x1, Kn.inv.ls(ls, m, ks, e, g, inv), nw, od, r), r0))))))
        case Inr{Inl{Tuple{+y, Tuple{+g1, Tuple{+u, Tuple{+go, Tuple{+jn, te}}}}}}}:
          %Equal.sym(Fl.Step, t, St.At(f, g1, F), te) : Rn.Seg(p, St.At(Fl.Code.op{o, c}, e, F), _)
          Is.op(f, zs, o, D => (@h3: Q.T(Rc.Same.code(c, Rc.Mode.wrap{Rc.Wrap{v, got, a, x, n, Rc.Wrap.sub(n, s, l, o), Rc.Wrap.and(s, x, ls, i, l, o), 1n+l, Rc.Code.one(D), Rc.Levels.add(zs, Some{z}), 1n+z}}, d, Rc.Levels.add(ls, None{}), m, ks)) -> Rn.Seg(p, St.At(Fl.Code.op{o, c}, e, F), St.At(D, g1, F))), K.and.l(Rc.Is.op(zs, o, f), Rc.Same.code(c, Rc.Mode.wrap{Rc.Wrap{v, got, a, x, n, Rc.Wrap.sub(n, s, l, o), Rc.Wrap.and(s, x, ls, i, l, o), 1n+l, Rc.Code.one(f), Rc.Levels.add(zs, Some{z}), 1n+z}}, d, Rc.Levels.add(ls, None{}), m, ks), h), +o1 => +c2 => +t0 => h3 => In.op.both(p, o, o1, c, c2, e, g1, F, Kn.op(zs, o, o1, e, g1, Kn.inv.ls(zs, z, ks, e, g1, jn), t0), +x12 => +r3 => +r2 => ih(Rc.Mode.wrap{Rc.Wrap{v, got, a, x, n, Rc.Wrap.sub(n, s, l, o), Rc.Wrap.and(s, x, ls, i, l, o), 1n+l, c2, Rc.Levels.add(zs, Some{z}), 1n+z}}, d, Rc.Levels.add(ls, None{}), m, ks, Fl.Val.snoc(e, x12), g, F, St.At(c2, Fl.Val.snoc(g1, x12), F), h3, (q, (Kn.inv.old(None{}, x12, ls, m, ks, e, g, inv, Unit{}), (nw, (Nx.old.next(q, o, ls, v, a, x, n, s, i, l, e, g, x12, Kn.inv.ls(ls, m, ks, e, g, inv), nw, od, r3), Inr{Inl{(y, (Fl.Val.snoc(g1, x12), (u, (go, (Kn.inv.one(x12, zs, z, ks, e, g1, jn), {==})))))}})))))))(K.and.r(Rc.Is.op(zs, o, f), Rc.Same.code(c, Rc.Mode.wrap{Rc.Wrap{v, got, a, x, n, Rc.Wrap.sub(n, s, l, o), Rc.Wrap.and(s, x, ls, i, l, o), 1n+l, Rc.Code.one(f), Rc.Levels.add(zs, Some{z}), 1n+z}}, d, Rc.Levels.add(ls, None{}), m, ks), h))
        case Inr{Inr{+bad}}:
          In.op.old(p, o, c, e, F, t, +x1 => +r => ih(Rc.Mode.wrap{Rc.Wrap{v, got, a, x, n, Rc.Wrap.sub(n, s, l, o), Rc.Wrap.and(s, x, ls, i, l, o), 1n+l, Rc.Code.one(f), Rc.Levels.add(zs, Some{z}), 1n+z}}, d, Rc.Levels.add(ls, None{}), m, ks, Fl.Val.snoc(e, x1), g, F, t, K.and.r(Rc.Is.op(zs, o, f), Rc.Same.code(c, Rc.Mode.wrap{Rc.Wrap{v, got, a, x, n, Rc.Wrap.sub(n, s, l, o), Rc.Wrap.and(s, x, ls, i, l, o), 1n+l, Rc.Code.one(f), Rc.Levels.add(zs, Some{z}), 1n+z}}, d, Rc.Levels.add(ls, None{}), m, ks), h), (q, (Kn.inv.old(None{}, x1, ls, m, ks, e, g, inv, Unit{}), (nw, (Nx.old.next(q, o, ls, v, a, x, n, s, i, l, e, g, x1, Kn.inv.ls(ls, m, ks, e, g, inv), nw, od, r), r0))))))

# The element
# -----------

def Found(+m: E.Mv(), +h: Fl.Code, +h2: Fl.Code, +e: Fl.Val, +F: Y.Frs()) -> Fl.Step:
  Fl.Step.found(m, h, h2, e, F)

# b, k and j are the array, its size and the index
def Ready(q: Sa.Vals4, +e: Fl.Val, +b: Fl.Atom, +k: Fl.Atom, +j: Fl.Atom, +y: U32) -> Data:
  match q:
    case Sa.Vals4{+A, +N, +X, +V}:
      K.P2(Sa.Is(e, b, A), K.P2(Sa.Is(e, k, Sa.Num(N)), Sa.Is(e, j, Sa.Num(Sa.Ix(y, N)))))

def at.ready(q: Sa.Vals4, +bs: List<&2, Fl.Block>, +e: Fl.Val, +F: Y.Frs(), +b: Fl.Atom, +k: Fl.Atom, +j: Fl.Atom, +h: Fl.Code, +h2: Fl.Code, +y: U32, r: Ready(q, e, b, k, j, y)) ->
  {Found(Sa.Lookv(q, y), h, h2, e, F) == Fl.State.step.of(bs, Fl.State{Fl.Code.at{b, k, j, h, h2}, e, F}) : Fl.Step}:
  match q:
    case Sa.Vals4{+A, +N, +X, +V}:
      match r:
        case Tuple{hb, Tuple{+hk, hj}}:
          +r2 = {Found(Fl.Val.look(A, U32.to_nat(N), U32.to_nat(Sa.Ix(y, N))), h, h2, e, F) : Fl.Step}
          %Equal.sym(E.Mv(), Fl.Atom.val(e, b), Some{A}, hb) : {r2 == Fl.Step.with(_, +v => Fl.Step.with2(Fl.Atom.val(e, k), Fl.Atom.val(e, j), y2 => z => Fl.Step.array(Fl.Val.index(Fl.Atom.is_nil(k), v, y2, z, n0 => i0 => Fl.Val.look(v, n0, i0)), h, h2, e, F))) : Fl.Step}
          %Equal.sym(E.Mv(), Fl.Atom.val(e, k), Some{Sa.Num(N)}, hk) : {r2 == Fl.Step.with2(_, Fl.Atom.val(e, j), y2 => z => Fl.Step.array(Fl.Val.index(Fl.Atom.is_nil(k), A, y2, z, n0 => i0 => Fl.Val.look(A, n0, i0)), h, h2, e, F)) : Fl.Step}
          %Equal.sym(E.Mv(), Fl.Atom.val(e, j), Some{Sa.Num(Sa.Ix(y, N))}, hj) : {r2 == Fl.Step.with2(Some{Sa.Num(N)}, _, y2 => z => Fl.Step.array(Fl.Val.index(Fl.Atom.is_nil(k), A, y2, z, n0 => i0 => Fl.Val.look(A, n0, i0)), h, h2, e, F)) : Fl.Step}
          %Equal.sym(Bool, Fl.Atom.is_nil(k), False{}, E.num.not.nil(e, k, N, hk)) : {r2 == Fl.Step.array(Fl.Val.index(_, A, Sa.Num(N), Sa.Num(Sa.Ix(y, N)), n0 => i0 => Fl.Val.look(A, n0, i0)), h, h2, e, F) : Fl.Step}
          {==}

def put.ready(q: Sa.Vals4, +bs: List<&2, Fl.Block>, +e: Fl.Val, +F: Y.Frs(), +b: Fl.Atom, +k: Fl.Atom, +j: Fl.Atom, +w: Fl.Atom, +h: Fl.Code, +h2: Fl.Code, +y: U32, hw: Sa.Is(e, w, Sa.Written(q)), r: Ready(q, e, b, k, j, y)) ->
  {Found(Sa.Write(q, y), h, h2, e, F) == Fl.State.step.of(bs, Fl.State{Fl.Code.put{b, k, j, w, h, h2}, e, F}) : Fl.Step}:
  match q:
    case Sa.Vals4{+A, +N, +X, +V}:
      match r:
        case Tuple{hb, Tuple{+hk, hj}}:
          +r2 = {Found(Fl.Val.write(A, U32.to_nat(N), U32.to_nat(Sa.Ix(y, N)), V), h, h2, e, F) : Fl.Step}
          %Equal.sym(E.Mv(), Fl.Atom.val(e, b), Some{A}, hb) : {r2 == Fl.Step.with2(_, Fl.Atom.val(e, w), +v => +w0 => Fl.Step.with2(Fl.Atom.val(e, k), Fl.Atom.val(e, j), y2 => z => Fl.Step.array(Fl.Val.index(Fl.Atom.is_nil(k), v, y2, z, n0 => i0 => Fl.Val.write(v, n0, i0, w0)), h, h2, e, F))) : Fl.Step}
          %Equal.sym(E.Mv(), Fl.Atom.val(e, w), Some{V}, hw) : {r2 == Fl.Step.with2(Some{A}, _, +v => +w0 => Fl.Step.with2(Fl.Atom.val(e, k), Fl.Atom.val(e, j), y2 => z => Fl.Step.array(Fl.Val.index(Fl.Atom.is_nil(k), v, y2, z, n0 => i0 => Fl.Val.write(v, n0, i0, w0)), h, h2, e, F))) : Fl.Step}
          %Equal.sym(E.Mv(), Fl.Atom.val(e, k), Some{Sa.Num(N)}, hk) : {r2 == Fl.Step.with2(_, Fl.Atom.val(e, j), y2 => z => Fl.Step.array(Fl.Val.index(Fl.Atom.is_nil(k), A, y2, z, n0 => i0 => Fl.Val.write(A, n0, i0, V)), h, h2, e, F)) : Fl.Step}
          %Equal.sym(E.Mv(), Fl.Atom.val(e, j), Some{Sa.Num(Sa.Ix(y, N))}, hj) : {r2 == Fl.Step.with2(Some{Sa.Num(N)}, _, y2 => z => Fl.Step.array(Fl.Val.index(Fl.Atom.is_nil(k), A, y2, z, n0 => i0 => Fl.Val.write(A, n0, i0, V)), h, h2, e, F)) : Fl.Step}
          %Equal.sym(Bool, Fl.Atom.is_nil(k), False{}, E.num.not.nil(e, k, N, hk)) : {r2 == Fl.Step.array(Fl.Val.index(_, A, Sa.Num(N), Sa.Num(Sa.Ix(y, N)), n0 => i0 => Fl.Val.write(A, n0, i0, V)), h, h2, e, F) : Fl.Step}
          {==}

def size.no(q: Sa.Vals4, +e: Fl.Val, +b: Fl.Atom, +k: Fl.Atom, +j: Fl.Atom, +y: U32, r: Ready(q, e, b, k, j, y)) -> {Fl.Atom.is_nil(k) == False{} : Bool}:
  match q:
    case Sa.Vals4{+A, +N, +X, +V}:
      match r:
        case Tuple{_, Tuple{+hk, _}}:
          E.num.not.nil(e, k, N, hk)

# the same values in the new code
def ready.new(q: Sa.Vals4, +e: Fl.Val, +b: Fl.Atom, +k: Fl.Atom, +j: Fl.Atom, +y: U32, +g: Fl.Val, +b1: Fl.Atom, +k1: Fl.Atom, +j1: Fl.Atom, hb: E.Hold(Fl.Atom.val(e, b), g, b1), hk: E.Hold(Fl.Atom.val(e, k), g, k1), hj: E.Hold(Fl.Atom.val(e, j), g, j1), r: Ready(q, e, b, k, j, y)) -> Ready(q, g, b1, k1, j1, y):
  match q:
    case Sa.Vals4{+A, +N, +X, +V}:
      match r:
        case Tuple{rb, Tuple{rk, rj}}:
          (E.hold.of(Fl.Atom.val(e, b), g, b1, A, hb, rb), (E.hold.of(Fl.Atom.val(e, k), g, k1, Sa.Num(N), hk, rk), E.hold.of(Fl.Atom.val(e, j), g, j1, Sa.Num(Sa.Ix(y, N)), hj, rj)))

def Known(+q: Sa.Vals4, +e: Fl.Val, +b: Fl.Atom, +k: Fl.Atom, +j: Fl.Atom) -> Data:
  Hp.Ex(U32, +y => K.P2({Sa.Index(q) == Sa.Num(y) : Fl.Val}, Ready(q, e, b, k, j, y)))

def known(q: Sa.Vals4, +ls: Rc.Levels(), +v: Maybe<&2, Fl.Atom>, +a: Fl.Atom, +x: Fl.Atom, +n: Nat, +s: Maybe<&2, Nat>, +i: Maybe<&2, Nat>, +l: Nat, +e: Fl.Val, +g: Fl.Val, +b: Fl.Atom, +k: Fl.Atom, +j: Fl.Atom, +il: Kn.Levs(ls, e, 0n, g), nw: Sa.New(q, v, a, x, g), od: Sa.Old(q, n, s, i, l, e), +h: Q.T(Rc.Wrap.is(ls, a, n, i, b, k, j))) -> Known(q, e, b, k, j):
  match q:
    case Sa.Vals4{+A, +N, +X, +V}:
      match nw od:
        case Tuple{+ha, _} Tuple{_, Tuple{+hn, Tuple{_, hi}}}:
          +h1 = {K.and.r(Rc.Atom.is(ls, b, a), Rc.Atom.is_loc(k, n) && Rc.Level.has(i, j), h) : Q.T(Rc.Atom.is_loc(k, n) && Rc.Level.has(i, j))}
          {\{Tuple: +y3 => \{Tuple: u2 => v3 => (y3, (u2, (Kn.both.back(b, a, e, g, A, Kn.atom(ls, b, a, e, g, il, K.and.l(Rc.Atom.is(ls, b, a), Rc.Atom.is_loc(k, n) && Rc.Level.has(i, j), h)), ha), ((%Equal.sym(Fl.Atom, k, Fl.Atom.loc{n}, Nx.loc.is(k, n, K.and.l(Rc.Atom.is_loc(k, n), Rc.Level.has(i, j), h1))) : Sa.Is(e, _, Sa.Num(N)); hn), v3)))); \{}}; \{}} : @h3: Hp.Ex(U32, +y4 => K.P2({X == Sa.Num(y4) : Fl.Val}, Sa.Is(e, j, Sa.Num(Sa.Ix(y4, N))))) -> Known(Sa.Vals4{A, N, X, V}, e, b, k, j)}({\{Some: +j0 => \{Tuple: +y => \{Tuple: u => v2 => t2 => (y, (u, Nx.level.has(Some{j0}, j, e, Sa.Num(Sa.Ix(y, N)), v2, t2))); \{}}; \{}}; \{None: h2 => t2 => K.ff(Hp.Ex(U32, +y => K.P2({X == Sa.Num(y) : Fl.Val}, Sa.Is(e, j, Sa.Num(Sa.Ix(y, N))))), t2); \{}}} : @i2: Maybe<&2, Nat> -> @h2: Sa.And(i2, e, X, N) -> @t2: Q.T(Rc.Level.has(i2, j)) -> Hp.Ex(U32, +y2 => K.P2({X == Sa.Num(y2) : Fl.Val}, Sa.Is(e, j, Sa.Num(Sa.Ix(y2, N)))))}(i, hi, K.and.r(Rc.Atom.is_loc(k, n), Rc.Level.has(i, j), h1)))

# Facts
# -----

def num.of(v: Fl.Val) -> U32:
  match v:
    case Fl.Val.u32{x}:
      x
    case _:
      0

# the index is one number
def one(+X: Fl.Val, +y: U32, +y1: U32, +u: {X == Sa.Num(y) : Fl.Val}, +u1: {X == Sa.Num(y1) : Fl.Val}) -> {y1 == y : U32}:
  Equal.cong(Fl.Val, U32, v => num.of(v), Sa.Num(y1), Sa.Num(y), Equal.trans(Fl.Val, Sa.Num(y1), X, Sa.Num(y), Equal.sym(Fl.Val, X, Sa.Num(y1), u1), u))

def no.num(-G: Type, +X: Fl.Val, +y: U32, +u: {X == Sa.Num(y) : Fl.Val}, h: {E.Val.is_num(X) == False{} : Bool}) -> G:
  K.ft(G, (%u : {E.Val.is_num(_) == False{} : Bool}; h))

def gone.write(+m: E.Mv(), +r: E.Mv(), +o: Fl.Val, +e: {m == Some{o} : E.Mv()}, h: {Fl.Val.if(m, r) == None{} : E.Mv()}) -> {r == None{} : E.Mv()}:
  %e : {Fl.Val.if(_, r) == None{} : E.Mv()}
  h

# A read
# ------

def rest.hit(+p: Js.Twin, +c: Fl.Code, +c0: Fl.Code, ihc: Sa.Ih(p, c), +d: Fl.Code, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +t: Fl.Step, +inv: Kn.Inv(ls, m, ks, e, g), +o: E.Mv(), +w: Fl.Val, +r: {o == Some{w} : E.Mv()}, te: {t == St.At(d, Fl.Val.snoc(g, w), F) : Fl.Step}, +h: Q.T(Rc.Same.code(c, Rc.Mode.same{}, d, Rc.Levels.add(ls, Some{m}), 1n+m, ks))) -> Rn.Seg(p, Found(o, c, c0, e, F), t):
  %Equal.sym(E.Mv(), o, Some{w}, r) : Rn.Seg(p, Found(_, c, c0, e, F), t)
  ihc(Rc.Mode.same{}, d, Rc.Levels.add(ls, Some{m}), 1n+m, ks, Fl.Val.snoc(e, w), Fl.Val.snoc(g, w), F, t, h, (te, Kn.inv.one(w, ls, m, ks, e, g, inv)))

def rest.miss(+p: Js.Twin, +c: Fl.Code, +c0: Fl.Code, ihd: Sa.Ih(p, c0), +f: Fl.Code, +zs: Rc.Levels(), +z: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g1: Fl.Val, +F: Y.Frs(), +t: Fl.Step, +jn: Kn.Inv(zs, z, ks, e, g1), +o: E.Mv(), +r: {o == None{} : E.Mv()}, te: {t == St.At(f, g1, F) : Fl.Step}, +h: Q.T(Rc.Same.code(c0, Rc.Mode.same{}, f, zs, z, ks))) -> Rn.Seg(p, Found(o, c, c0, e, F), t):
  %Equal.sym(E.Mv(), o, None{}, r) : Rn.Seg(p, Found(_, c, c0, e, F), t)
  ihd(Rc.Mode.same{}, f, zs, z, ks, e, g1, F, t, h, (te, jn))

def read(+p: Js.Twin, +c: Fl.Code, +c0: Fl.Code, ihc: Sa.Ih(p, c), ihd: Sa.Ih(p, c0), +b: Fl.Atom, +k: Fl.Atom, +j: Fl.Atom, +got: Bool, +a: Fl.Atom, +x: Fl.Atom, +n: Nat, +s: Maybe<&2, Nat>, +i: Maybe<&2, Nat>, +l: Nat, +f: Fl.Code, +zs: Rc.Levels(), +z: Nat, +d: Fl.Code, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +t: Fl.Step, +h: Q.T(Rc.Wrap.is(ls, a, n, i, b, k, j) && (Rc.Same.code(c, Rc.Mode.same{}, d, Rc.Levels.add(ls, Some{m}), 1n+m, ks) && Rc.Same.code(c0, Rc.Mode.same{}, f, zs, z, ks))), w: Sa.Wrapped(Rc.Wrap{None{}, got, a, x, n, s, i, l, f, zs, z}, d, ls, m, ks, e, g, F, t)) -> Rn.Seg(p, St.At(Fl.Code.at{b, k, j, c, c0}, e, F), t):
  match w:
    case Tuple{+q, Tuple{+inv, Tuple{+nw, Tuple{+od, r0}}}}:
      {\{Tuple: +y => \{Tuple: +u => +rd => Rn.old.do(p, Fl.State{Fl.Code.at{b, k, j, c, c0}, e, F}, t, +fi => (%at.ready(q, Js.Raw(p), e, F, b, k, j, c, c0, y, rd) : Rn.Seg(p, _, t); {\{Inl: \{Tuple: +y1 => \{Tuple: +w2 => \{Tuple: +u1 => \{Tuple: +res => \{Tuple: _ => te => rest.hit(p, c, c0, ihc, d, ls, m, ks, e, g, F, t, inv, Sa.Lookv(q, y), w2, (%one(Sa.Index(q), y, y1, u, u1) : {Sa.Lookv(q, _) == Some{w2} : E.Mv()}; res), te, K.and.l(Rc.Same.code(c, Rc.Mode.same{}, d, Rc.Levels.add(ls, Some{m}), 1n+m, ks), Rc.Same.code(c0, Rc.Mode.same{}, f, zs, z, ks), K.and.r(Rc.Wrap.is(ls, a, n, i, b, k, j), Rc.Same.code(c, Rc.Mode.same{}, d, Rc.Levels.add(ls, Some{m}), 1n+m, ks) && Rc.Same.code(c0, Rc.Mode.same{}, f, zs, z, ks), h))); \{}}; \{}}; \{}}; \{}}; \{}}; \{Inr: \{Inl: \{Tuple: +y1 => \{Tuple: +g1 => \{Tuple: +u1 => \{Tuple: +go => \{Tuple: +jn => te => rest.miss(p, c, c0, ihd, f, zs, z, ks, e, g1, F, t, jn, Sa.Lookv(q, y), By.bool(got, got2 => @h4: Sa.Gone(got2, None{}, q, y) -> {Sa.Lookv(q, y) == None{} : E.Mv()}, h4 => h4, h4 => {\{Some: _ => h3 => h3; \{None: h3 => {==}; \{}}} : @o2: E.Mv() -> @h3: {Fl.Val.if(o2, o2) == None{} : E.Mv()} -> {o2 == None{} : E.Mv()}}(Sa.Lookv(q, y), h4))((%one(Sa.Index(q), y, y1, u, u1) : Sa.Gone(got, None{}, q, _); go)), te, K.and.r(Rc.Same.code(c, Rc.Mode.same{}, d, Rc.Levels.add(ls, Some{m}), 1n+m, ks), Rc.Same.code(c0, Rc.Mode.same{}, f, zs, z, ks), K.and.r(Rc.Wrap.is(ls, a, n, i, b, k, j), Rc.Same.code(c, Rc.Mode.same{}, d, Rc.Levels.add(ls, Some{m}), 1n+m, ks) && Rc.Same.code(c0, Rc.Mode.same{}, f, zs, z, ks), h))); \{}}; \{}}; \{}}; \{}}; \{}}; \{Inr: \{Inl: nn => no.num(Rn.Seg(p, Found(Sa.Lookv(q, y), c, c0, e, F), t), Sa.Index(q), y, u, nn); \{Inr: \{Tuple: no => _ => Empty.absurd(Rn.Seg(p, Found(Sa.Lookv(q, y), c, c0, e, F), t), no); \{}}; \{}}}; \{}}}; \{}}} : @r02: Sa.Out(None{}, got, q, d, f, zs, z, ks, e, g, F, t) -> Rn.Seg(p, Found(Sa.Lookv(q, y), c, c0, e, F), t)}(r0))); \{}}; \{}} : @kn2: Known(q, e, b, k, j) -> Rn.Seg(p, St.At(Fl.Code.at{b, k, j, c, c0}, e, F), t)}(known(q, ls, None{}, a, x, n, s, i, l, e, g, b, k, j, Kn.inv.ls(ls, m, ks, e, g, inv), nw, od, K.and.l(Rc.Wrap.is(ls, a, n, i, b, k, j), Rc.Same.code(c, Rc.Mode.same{}, d, Rc.Levels.add(ls, Some{m}), 1n+m, ks) && Rc.Same.code(c0, Rc.Mode.same{}, f, zs, z, ks), h)))

