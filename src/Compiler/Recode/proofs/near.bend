# recode: the new code gets the element before the size of the array
# ==================================================================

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
import ./wrap.bend as Wr
import ../../Select/proofs/tree_view.bend as Tv
import ../../Select/proofs/join_got.bend as G

# Levels
# ------

def levs.len(ls: Rc.Levels(), +e: Fl.Val, +i: Nat, +g: Fl.Val, h: Kn.Levs(ls, e, i, g)) -> {Fl.Val.length(e) == Nat.add(List.length(&2, Maybe<&2, Nat>, ls), i) : Nat}:
  match ls:
    case Nil{}:
      h
    case Con{_, +rest}:
      match h:
        case Tuple{_, k}:
          Equal.trans(Nat, Fl.Val.length(e), Nat.add(List.length(&2, Maybe<&2, Nat>, rest), 1n+i), 1n+Nat.add(List.length(&2, Maybe<&2, Nat>, rest), i), levs.len(rest, e, 1n+i, g, k), K.add.succ(List.length(&2, Maybe<&2, Nat>, rest), i))

def len.ls(+ls: Rc.Levels(), +e: Fl.Val, +g: Fl.Val, h: Kn.Levs(ls, e, 0n, g)) -> {Fl.Val.length(e) == List.length(&2, Maybe<&2, Nat>, ls) : Nat}:
  Equal.trans(Nat, Fl.Val.length(e), Nat.add(List.length(&2, Maybe<&2, Nat>, ls), 0n), List.length(&2, Maybe<&2, Nat>, ls), levs.len(ls, e, 0n, g, h), K.add.zero(List.length(&2, Maybe<&2, Nat>, ls)))

def lt.at(v: Fl.Val, i: Nat, h: Q.T(Nat.is_lt(i, Fl.Val.length(v)))) -> Hp.Ex(Fl.Val, +x => {Fl.Val.at(v, i) == Some{x} : E.Mv()}):
  match v i:
    case Fl.Val.con{+x, _} 0n:
      (x, {==})
    case Fl.Val.con{_, +y} 1n+(+j):
      lt.at(y, j, h)
    case Fl.Val.lab{+a0} 0n:
      K.ff(Hp.Ex(Fl.Val, +x => {Fl.Val.at(Fl.Val.lab{a0}, 0n) == Some{x} : E.Mv()}), h)
    case Fl.Val.lab{+a0} 1n+(+j):
      K.ff(Hp.Ex(Fl.Val, +x => {Fl.Val.at(Fl.Val.lab{a0}, 1n+j) == Some{x} : E.Mv()}), h)
    case Fl.Val.rfl{} 0n:
      K.ff(Hp.Ex(Fl.Val, +x => {Fl.Val.at(Fl.Val.rfl{}, 0n) == Some{x} : E.Mv()}), h)
    case Fl.Val.rfl{} 1n+(+j):
      K.ff(Hp.Ex(Fl.Val, +x => {Fl.Val.at(Fl.Val.rfl{}, 1n+j) == Some{x} : E.Mv()}), h)
    case Fl.Val.opq{} 0n:
      K.ff(Hp.Ex(Fl.Val, +x => {Fl.Val.at(Fl.Val.opq{}, 0n) == Some{x} : E.Mv()}), h)
    case Fl.Val.opq{} 1n+(+j):
      K.ff(Hp.Ex(Fl.Val, +x => {Fl.Val.at(Fl.Val.opq{}, 1n+j) == Some{x} : E.Mv()}), h)
    case Fl.Val.tup{+a0, +a1, +a2} 0n:
      K.ff(Hp.Ex(Fl.Val, +x => {Fl.Val.at(Fl.Val.tup{a0, a1, a2}, 0n) == Some{x} : E.Mv()}), h)
    case Fl.Val.tup{+a0, +a1, +a2} 1n+(+j):
      K.ff(Hp.Ex(Fl.Val, +x => {Fl.Val.at(Fl.Val.tup{a0, a1, a2}, 1n+j) == Some{x} : E.Mv()}), h)
    case Fl.Val.ctor{+a0, +a1} 0n:
      K.ff(Hp.Ex(Fl.Val, +x => {Fl.Val.at(Fl.Val.ctor{a0, a1}, 0n) == Some{x} : E.Mv()}), h)
    case Fl.Val.ctor{+a0, +a1} 1n+(+j):
      K.ff(Hp.Ex(Fl.Val, +x => {Fl.Val.at(Fl.Val.ctor{a0, a1}, 1n+j) == Some{x} : E.Mv()}), h)
    case Fl.Val.nat{+a0} 0n:
      K.ff(Hp.Ex(Fl.Val, +x => {Fl.Val.at(Fl.Val.nat{a0}, 0n) == Some{x} : E.Mv()}), h)
    case Fl.Val.nat{+a0} 1n+(+j):
      K.ff(Hp.Ex(Fl.Val, +x => {Fl.Val.at(Fl.Val.nat{a0}, 1n+j) == Some{x} : E.Mv()}), h)
    case Fl.Val.u32{+a0} 0n:
      K.ff(Hp.Ex(Fl.Val, +x => {Fl.Val.at(Fl.Val.u32{a0}, 0n) == Some{x} : E.Mv()}), h)
    case Fl.Val.u32{+a0} 1n+(+j):
      K.ff(Hp.Ex(Fl.Val, +x => {Fl.Val.at(Fl.Val.u32{a0}, 1n+j) == Some{x} : E.Mv()}), h)
    case Fl.Val.word{+a0, +a1} 0n:
      K.ff(Hp.Ex(Fl.Val, +x => {Fl.Val.at(Fl.Val.word{a0, a1}, 0n) == Some{x} : E.Mv()}), h)
    case Fl.Val.word{+a0, +a1} 1n+(+j):
      K.ff(Hp.Ex(Fl.Val, +x => {Fl.Val.at(Fl.Val.word{a0, a1}, 1n+j) == Some{x} : E.Mv()}), h)
    case Fl.Val.odd{+a0} 0n:
      K.ff(Hp.Ex(Fl.Val, +x => {Fl.Val.at(Fl.Val.odd{a0}, 0n) == Some{x} : E.Mv()}), h)
    case Fl.Val.odd{+a0} 1n+(+j):
      K.ff(Hp.Ex(Fl.Val, +x => {Fl.Val.at(Fl.Val.odd{a0}, 1n+j) == Some{x} : E.Mv()}), h)
    case Fl.Val.fun{+a0, +a1} 0n:
      K.ff(Hp.Ex(Fl.Val, +x => {Fl.Val.at(Fl.Val.fun{a0, a1}, 0n) == Some{x} : E.Mv()}), h)
    case Fl.Val.fun{+a0, +a1} 1n+(+j):
      K.ff(Hp.Ex(Fl.Val, +x => {Fl.Val.at(Fl.Val.fun{a0, a1}, 1n+j) == Some{x} : E.Mv()}), h)
    case Fl.Val.exp{+a0, +a1} 0n:
      K.ff(Hp.Ex(Fl.Val, +x => {Fl.Val.at(Fl.Val.exp{a0, a1}, 0n) == Some{x} : E.Mv()}), h)
    case Fl.Val.exp{+a0, +a1} 1n+(+j):
      K.ff(Hp.Ex(Fl.Val, +x => {Fl.Val.at(Fl.Val.exp{a0, a1}, 1n+j) == Some{x} : E.Mv()}), h)
    case Fl.Val.nil{} 0n:
      K.ff(Hp.Ex(Fl.Val, +x => {Fl.Val.at(Fl.Val.nil{}, 0n) == Some{x} : E.Mv()}), h)
    case Fl.Val.nil{} 1n+(+j):
      K.ff(Hp.Ex(Fl.Val, +x => {Fl.Val.at(Fl.Val.nil{}, 1n+j) == Some{x} : E.Mv()}), h)

def there.lt(+g: Fl.Val, +i: Nat, +m: Nat, +l: {Fl.Val.length(g) == m : Nat}, h: Q.T(Nat.is_lt(i, m))) -> Hp.Ex(Fl.Val, +x => {Fl.Val.at(g, i) == Some{x} : E.Mv()}):
  lt.at(g, i, (%Equal.sym(Nat, Fl.Val.length(g), m, l) : Q.T(Nat.is_lt(i, _)); h))

def there(a: Fl.Atom, +g: Fl.Val, +m: Nat, +l: {Fl.Val.length(g) == m : Nat}, h: Q.T(Rc.Atom.is_there(a, m))) -> Hp.Ex(Fl.Val, +x => Sa.Is(g, a, x)):
  match a:
    case Fl.Atom.loc{+i}:
      there.lt(g, i, m, l, h)
    case Fl.Atom.imm{+v}:
      (v, {==})

# The element
# -----------

def q4(+A: Fl.Val, +N: U32, +X: Fl.Val, +V: Fl.Val) -> Sa.Vals4:
  Sa.Vals4{A, N, X, V}

def enter(+p: Js.Twin, +h: Fl.Code, ihh: Sa.Ih(p, h), +v: Maybe<&2, Fl.Atom>, +b: Fl.Atom, +x: Fl.Atom, +f: Fl.Code, +d1: Fl.Code, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +inv: Kn.Inv(ls, m, ks, e, g), +A: Fl.Val, +N: U32, +X: Fl.Val, +V: Fl.Val, +nw: Sa.New(q4(A, N, X, V), v, b, x, g), +t: Fl.Step, +h1: Q.T(Rc.Same.code(h, Rc.Mode.wrap{Rc.Wrap.start(v, b, x, List.length(&2, Maybe<&2, Nat>, ls), f, Rc.Levels.more(ls, 1n, m), 1n+m)}, d1, Rc.Levels.add(ls, None{}), m, ks)), out: Sa.Out(v, False{}, q4(A, N, X, V), d1, f, Rc.Levels.more(ls, 1n, m), 1n+m, ks, Fl.Val.snoc(e, Sa.Num(N)), g, F, t)) -> Rn.Seg(p, St.At(h, Fl.Val.snoc(e, Sa.Num(N)), F), t):
  +n = {List.length(&2, Maybe<&2, Nat>, ls) : Nat}
  +l = {len.ls(ls, e, g, Kn.inv.ls(ls, m, ks, e, g, inv)) : {Fl.Val.length(e) == n : Nat}}
  ihh(Rc.Mode.wrap{Rc.Wrap.start(v, b, x, List.length(&2, Maybe<&2, Nat>, ls), f, Rc.Levels.more(ls, 1n, m), 1n+m)}, d1, Rc.Levels.add(ls, None{}), m, ks, Fl.Val.snoc(e, Sa.Num(N)), g, F, t, h1, (q4(A, N, X, V), (Kn.inv.old(None{}, Sa.Num(N), ls, m, ks, e, g, inv, Unit{}), (nw, ((G.len.level(e, Sa.Num(N), n, l), (G.at.level(e, Sa.Num(N), n, l), (Unit{}, Unit{}))), out)))))

def if.look(m: E.Mv(), +r: E.Mv(), +w: Fl.Val, h: {Fl.Val.if(m, r) == Some{w} : E.Mv()}) -> K.P2({r == Some{w} : E.Mv()}, Hp.Ex(Fl.Val, +o => {m == Some{o} : E.Mv()})):
  match m:
    case Some{+o}:
      (h, (o, {==}))
    case None{}:
      K.none.some(Fl.Val, K.P2({r == Some{w} : E.Mv()}, Hp.Ex(Fl.Val, +o => {None{} == Some{o} : E.Mv()})), w, h)

def term.is(+g: Fl.Val, +a: Fl.Atom, +A: Fl.Val, +ha: Sa.Is(g, a, A), t: Q.T(Fl.Val.is_term(A))) -> Q.T(Fl.Atom.is_term(g, a)):
  %Equal.sym(E.Mv(), Fl.Atom.val(g, a), Some{A}, ha) : Q.T(Fl.Val.is_term(Maybe.default(&2, Fl.Val, _, Fl.Val.nil{})))
  t

# its size in the new code
def len.step(+bs: List<&2, Fl.Block>, +g: Fl.Val, +F: Y.Frs(), +a2: Fl.Atom, +f: Fl.Code, +d2: Fl.Code, +A: Fl.Val, +r: E.Mv(), +ha: Sa.Is(g, a2, A), +hs: {Fl.Val.size(A) == r : E.Mv()}) -> {Wr.Found(r, f, d2, g, F) == Fl.State.step.of(bs, Fl.State{Fl.Code.len{a2, f, d2}, g, F}) : Fl.Step}:
  +u = {Wr.Found(r, f, d2, g, F) : Fl.Step}
  %Equal.sym(E.Mv(), Fl.Atom.val(g, a2), Some{A}, ha) : {u == Fl.Step.with(_, w => Fl.Step.found(Fl.Val.size(w), f, d2, g, F)) : Fl.Step}
  %Equal.sym(E.Mv(), Fl.Val.size(A), r, hs) : {u == Fl.Step.found(_, f, d2, g, F) : Fl.Step}
  {==}

def after.no(+p: Js.Twin, +h: Fl.Code, ihh: Sa.Ih(p, h), +v: Maybe<&2, Fl.Atom>, +b: Fl.Atom, +x: Fl.Atom, +f: Fl.Code, +d1: Fl.Code, +a2: Fl.Atom, +d2: Fl.Code, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +inv: Kn.Inv(ls, m, ks, e, g), +A: Fl.Val, +N: U32, +y: U32, +V: Fl.Val, +nw: Sa.New(q4(A, N, Sa.Num(y), V), v, b, x, g), +hs: {Fl.Val.size(A) == Some{Sa.Num(N)} : E.Mv()}, +ha2: Sa.Is(g, a2, A), +ta: Q.T(Fl.Val.is_term(A)), +h1: Q.T(Rc.Same.code(h, Rc.Mode.wrap{Rc.Wrap.start(v, b, x, List.length(&2, Maybe<&2, Nat>, ls), f, Rc.Levels.more(ls, 1n, m), 1n+m)}, d1, Rc.Levels.add(ls, None{}), m, ks)), +no: {Fl.Val.if(Sa.Lookv(q4(A, N, Sa.Num(y), V), y), Sa.Res(v, q4(A, N, Sa.Num(y), V), y)) == None{} : E.Mv()}) -> Rn.Seg(p, St.At(h, Fl.Val.snoc(e, Sa.Num(N)), F), St.At(Fl.Code.len{a2, f, d2}, g, F)):
  Rn.new.do(p, St.At(h, Fl.Val.snoc(e, Sa.Num(N)), F), Fl.State{Fl.Code.len{a2, f, d2}, g, F}, {==}, {==}, term.is(g, a2, A, ha2, ta), (%len.step(Js.Mid(p), g, F, a2, f, d2, A, Some{Sa.Num(N)}, ha2, hs) : Rn.Seg(p, St.At(h, Fl.Val.snoc(e, Sa.Num(N)), F), _);
    enter(p, h, ihh, v, b, x, f, d1, ls, m, ks, e, g, F, inv, A, N, Sa.Num(y), V, nw, St.At(f, Fl.Val.snoc(g, Sa.Num(N)), F), h1, Inr{Inl{(y, (Fl.Val.snoc(g, Sa.Num(N)), ({==}, (no, (Kn.inv.one(Sa.Num(N), ls, m, ks, e, g, inv), {==})))))}})))

def after.hit(+p: Js.Twin, +h: Fl.Code, ihh: Sa.Ih(p, h), +v: Maybe<&2, Fl.Atom>, +b: Fl.Atom, +x: Fl.Atom, +f: Fl.Code, +d1: Fl.Code, +a2: Fl.Atom, +d2: Fl.Code, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +inv: Kn.Inv(ls, m, ks, e, g), +A: Fl.Val, +N: U32, +y: U32, +V: Fl.Val, +nw: Sa.New(q4(A, N, Sa.Num(y), V), v, b, x, g), +hs: {Fl.Val.size(A) == Some{Sa.Num(N)} : E.Mv()}, +ha2: Sa.Is(g, a2, A), +ta: Q.T(Fl.Val.is_term(A)), +h1: Q.T(Rc.Same.code(h, Rc.Mode.wrap{Rc.Wrap.start(v, b, x, List.length(&2, Maybe<&2, Nat>, ls), f, Rc.Levels.more(ls, 1n, m), 1n+m)}, d1, Rc.Levels.add(ls, None{}), m, ks)), +w: Fl.Val, r: K.P2({Sa.Res(v, q4(A, N, Sa.Num(y), V), y) == Some{w} : E.Mv()}, Sa.There(q4(A, N, Sa.Num(y), V), y))) -> Rn.Seg(p, St.At(h, Fl.Val.snoc(e, Sa.Num(N)), F), St.At(d1, Fl.Val.snoc(g, w), F)):
  match r:
    case Tuple{+r1, th}:
      enter(p, h, ihh, v, b, x, f, d1, ls, m, ks, e, g, F, inv, A, N, Sa.Num(y), V, nw, St.At(d1, Fl.Val.snoc(g, w), F), h1, Inl{(y, (w, ({==}, (r1, (th, {==})))))})

def after.go(r: E.Mv(), +p: Js.Twin, +h: Fl.Code, ihh: Sa.Ih(p, h), +v: Maybe<&2, Fl.Atom>, +b: Fl.Atom, +x: Fl.Atom, +f: Fl.Code, +d1: Fl.Code, +a2: Fl.Atom, +d2: Fl.Code, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +inv: Kn.Inv(ls, m, ks, e, g), +A: Fl.Val, +N: U32, +y: U32, +V: Fl.Val, +nw: Sa.New(q4(A, N, Sa.Num(y), V), v, b, x, g), +hs: {Fl.Val.size(A) == Some{Sa.Num(N)} : E.Mv()}, +ha2: Sa.Is(g, a2, A), +ta: Q.T(Fl.Val.is_term(A)), +h1: Q.T(Rc.Same.code(h, Rc.Mode.wrap{Rc.Wrap.start(v, b, x, List.length(&2, Maybe<&2, Nat>, ls), f, Rc.Levels.more(ls, 1n, m), 1n+m)}, d1, Rc.Levels.add(ls, None{}), m, ks)), q: {Fl.Val.if(Sa.Lookv(q4(A, N, Sa.Num(y), V), y), Sa.Res(v, q4(A, N, Sa.Num(y), V), y)) == r : E.Mv()}) -> Rn.Seg(p, St.At(h, Fl.Val.snoc(e, Sa.Num(N)), F), Wr.Found(r, d1, Fl.Code.len{a2, f, d2}, g, F)):
  match r:
    case None{}:
      after.no(p, h, ihh, v, b, x, f, d1, a2, d2, ls, m, ks, e, g, F, inv, A, N, y, V, nw, hs, ha2, ta, h1, q)
    case Some{+w}:
      after.hit(p, h, ihh, v, b, x, f, d1, a2, d2, ls, m, ks, e, g, F, inv, A, N, y, V, nw, hs, ha2, ta, h1, w, if.look(Sa.Lookv(q4(A, N, Sa.Num(y), V), y), Sa.Res(v, q4(A, N, Sa.Num(y), V), y), w, q))

def after(+p: Js.Twin, +h: Fl.Code, ihh: Sa.Ih(p, h), +v: Maybe<&2, Fl.Atom>, +b: Fl.Atom, +x: Fl.Atom, +f: Fl.Code, +d1: Fl.Code, +a2: Fl.Atom, +d2: Fl.Code, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +inv: Kn.Inv(ls, m, ks, e, g), +A: Fl.Val, +N: U32, +y: U32, +V: Fl.Val, +nw: Sa.New(q4(A, N, Sa.Num(y), V), v, b, x, g), +hs: {Fl.Val.size(A) == Some{Sa.Num(N)} : E.Mv()}, +ha2: Sa.Is(g, a2, A), +ta: Q.T(Fl.Val.is_term(A)), +h1: Q.T(Rc.Same.code(h, Rc.Mode.wrap{Rc.Wrap.start(v, b, x, List.length(&2, Maybe<&2, Nat>, ls), f, Rc.Levels.more(ls, 1n, m), 1n+m)}, d1, Rc.Levels.add(ls, None{}), m, ks))) -> Rn.Seg(p, St.At(h, Fl.Val.snoc(e, Sa.Num(N)), F), Wr.Found(Fl.Val.if(Sa.Lookv(q4(A, N, Sa.Num(y), V), y), Sa.Res(v, q4(A, N, Sa.Num(y), V), y)), d1, Fl.Code.len{a2, f, d2}, g, F)):
  after.go(Fl.Val.if(Sa.Lookv(q4(A, N, Sa.Num(y), V), y), Sa.Res(v, q4(A, N, Sa.Num(y), V), y)), p, h, ihh, v, b, x, f, d1, a2, d2, ls, m, ks, e, g, F, inv, A, N, y, V, nw, hs, ha2, ta, h1, {==})

def at.near(+bs: List<&2, Fl.Block>, +g: Fl.Val, +F: Y.Frs(), +b: Fl.Atom, +k: Fl.Atom, +x: Fl.Atom, +d1: Fl.Code, +h2: Fl.Code, +A: Fl.Val, +X: Fl.Val, +r: E.Mv(), +hb: Sa.Is(g, b, A), +hk: Q.T(Fl.Atom.is_nil(k)), +hx: Sa.Is(g, x, X), +hs: {Fl.Val.size(A) == r : E.Mv()}) -> {Fl.Step.array(Fl.Val.near(r, A, X, n0 => i0 => Fl.Val.look(A, n0, i0)), d1, h2, g, F) == Fl.State.step.of(bs, Fl.State{Fl.Code.at{b, k, x, d1, h2}, g, F}) : Fl.Step}:
  +u = {Fl.Step.array(Fl.Val.near(r, A, X, n0 => i0 => Fl.Val.look(A, n0, i0)), d1, h2, g, F) : Fl.Step}
  %Equal.sym(E.Mv(), Fl.Atom.val(g, b), Some{A}, hb) : {u == Fl.Step.with(_, +v => Fl.Step.with2(Fl.Atom.val(g, k), Fl.Atom.val(g, x), y => z => Fl.Step.array(Fl.Val.index(Fl.Atom.is_nil(k), v, y, z, n0 => i0 => Fl.Val.look(v, n0, i0)), d1, h2, g, F))) : Fl.Step}
  %Equal.sym(Fl.Atom, k, Fl.Atom.imm{Fl.Val.nil{}}, E.nil.is(k, hk)) : {u == Fl.Step.with2(Fl.Atom.val(g, _), Fl.Atom.val(g, x), y => z => Fl.Step.array(Fl.Val.index(Fl.Atom.is_nil(_), A, y, z, n0 => i0 => Fl.Val.look(A, n0, i0)), d1, h2, g, F)) : Fl.Step}
  %Equal.sym(E.Mv(), Fl.Atom.val(g, x), Some{X}, hx) : {u == Fl.Step.with2(Some{Fl.Val.nil{}}, _, y => z => Fl.Step.array(Fl.Val.index(True{}, A, y, z, n0 => i0 => Fl.Val.look(A, n0, i0)), d1, h2, g, F)) : Fl.Step}
  %Equal.sym(E.Mv(), Fl.Val.size(A), r, hs) : {u == Fl.Step.array(Fl.Val.near(_, A, X, n0 => i0 => Fl.Val.look(A, n0, i0)), d1, h2, g, F) : Fl.Step}
  {==}

def put.near(+bs: List<&2, Fl.Block>, +g: Fl.Val, +F: Y.Frs(), +b: Fl.Atom, +k: Fl.Atom, +x: Fl.Atom, +v0: Fl.Atom, +d1: Fl.Code, +h2: Fl.Code, +A: Fl.Val, +X: Fl.Val, +V: Fl.Val, +r: E.Mv(), +hb: Sa.Is(g, b, A), +hk: Q.T(Fl.Atom.is_nil(k)), +hx: Sa.Is(g, x, X), +hv: Sa.Is(g, v0, V), +hs: {Fl.Val.size(A) == r : E.Mv()}) -> {Fl.Step.array(Fl.Val.near(r, A, X, n0 => i0 => Fl.Val.write(A, n0, i0, V)), d1, h2, g, F) == Fl.State.step.of(bs, Fl.State{Fl.Code.put{b, k, x, v0, d1, h2}, g, F}) : Fl.Step}:
  +u = {Fl.Step.array(Fl.Val.near(r, A, X, n0 => i0 => Fl.Val.write(A, n0, i0, V)), d1, h2, g, F) : Fl.Step}
  %Equal.sym(E.Mv(), Fl.Atom.val(g, b), Some{A}, hb) : {u == Fl.Step.with2(_, Fl.Atom.val(g, v0), +v => +w0 => Fl.Step.with2(Fl.Atom.val(g, k), Fl.Atom.val(g, x), y => z => Fl.Step.array(Fl.Val.index(Fl.Atom.is_nil(k), v, y, z, n0 => i0 => Fl.Val.write(v, n0, i0, w0)), d1, h2, g, F))) : Fl.Step}
  %Equal.sym(E.Mv(), Fl.Atom.val(g, v0), Some{V}, hv) : {u == Fl.Step.with2(Some{A}, _, +v => +w0 => Fl.Step.with2(Fl.Atom.val(g, k), Fl.Atom.val(g, x), y => z => Fl.Step.array(Fl.Val.index(Fl.Atom.is_nil(k), v, y, z, n0 => i0 => Fl.Val.write(v, n0, i0, w0)), d1, h2, g, F))) : Fl.Step}
  %Equal.sym(Fl.Atom, k, Fl.Atom.imm{Fl.Val.nil{}}, E.nil.is(k, hk)) : {u == Fl.Step.with2(Fl.Atom.val(g, _), Fl.Atom.val(g, x), y => z => Fl.Step.array(Fl.Val.index(Fl.Atom.is_nil(_), A, y, z, n0 => i0 => Fl.Val.write(A, n0, i0, V)), d1, h2, g, F)) : Fl.Step}
  %Equal.sym(E.Mv(), Fl.Atom.val(g, x), Some{X}, hx) : {u == Fl.Step.with2(Some{Fl.Val.nil{}}, _, y => z => Fl.Step.array(Fl.Val.index(True{}, A, y, z, n0 => i0 => Fl.Val.write(A, n0, i0, V)), d1, h2, g, F)) : Fl.Step}
  %Equal.sym(E.Mv(), Fl.Val.size(A), r, hs) : {u == Fl.Step.array(Fl.Val.near(_, A, X, n0 => i0 => Fl.Val.write(A, n0, i0, V)), d1, h2, g, F) : Fl.Step}
  {==}

# a number, or none
def num.case(X: Fl.Val) -> Gc.Alt({E.Val.is_num(X) == False{} : Bool}, Hp.Ex(U32, +y => {X == Sa.Num(y) : Fl.Val})):
  match X:
    case Fl.Val.lab{+a0}:
      Inl{{==}}
    case Fl.Val.rfl{}:
      Inl{{==}}
    case Fl.Val.opq{}:
      Inl{{==}}
    case Fl.Val.tup{+a0, +a1, +a2}:
      Inl{{==}}
    case Fl.Val.ctor{+a0, +a1}:
      Inl{{==}}
    case Fl.Val.nat{+a0}:
      Inl{{==}}
    case Fl.Val.u32{+a0}:
      Inr{(a0, {==})}
    case Fl.Val.word{+a0, +a1}:
      Inl{{==}}
    case Fl.Val.odd{+a0}:
      Inl{{==}}
    case Fl.Val.fun{+a0, +a1}:
      Inl{{==}}
    case Fl.Val.exp{+a0, +a1}:
      Inl{{==}}
    case Fl.Val.nil{}:
      Inl{{==}}
    case Fl.Val.con{+a0, +a1}:
      Inl{{==}}

def term.un(+g: Fl.Val, +a: Fl.Atom, +A: Fl.Val, +ha: Sa.Is(g, a, A), t: Q.T(Fl.Atom.is_term(g, a))) -> Q.T(Fl.Val.is_term(A)):
  %ha : Q.T(Fl.Val.is_term(Maybe.default(&2, Fl.Val, _, Fl.Val.nil{})))
  t

# a write is fine when there is no element at the index
def skips.near(+g: Fl.Val, +b: Fl.Atom, +k: Fl.Atom, +x: Fl.Atom, +A: Fl.Val, +X: Fl.Val, +r: E.Mv(), +hb: Sa.Is(g, b, A), +hk: Q.T(Fl.Atom.is_nil(k)), +hx: Sa.Is(g, x, X), +hs: {Fl.Val.size(A) == r : E.Mv()}, t: Q.T(Fl.Found.is_none(Fl.Val.near(r, A, X, n0 => i0 => Fl.Val.look(A, n0, i0))))) ->
  Q.T(Fl.Val.skips(Fl.Atom.is_nil(k), Maybe.default(&2, Fl.Val, Fl.Atom.val(g, b), Fl.Val.nil{}), Fl.Atom.val(g, x))):
  %Equal.sym(Bool, Fl.Atom.is_nil(k), True{}, hk) : Q.T(Fl.Val.skips(_, Maybe.default(&2, Fl.Val, Fl.Atom.val(g, b), Fl.Val.nil{}), Fl.Atom.val(g, x)))
  %Equal.sym(E.Mv(), Fl.Atom.val(g, b), Some{A}, hb) : Q.T(Fl.Val.skips(True{}, Maybe.default(&2, Fl.Val, _, Fl.Val.nil{}), Fl.Atom.val(g, x)))
  %Equal.sym(E.Mv(), Fl.Atom.val(g, x), Some{X}, hx) : Q.T(Fl.Val.skips(True{}, A, _))
  %Equal.sym(E.Mv(), Fl.Val.size(A), r, hs) : Q.T(Fl.Found.is_none(Fl.Val.near(_, A, X, n0 => i0 => Fl.Val.look(A, n0, i0))))
  t

def fine.skips(+g: Fl.Val, +b: Fl.Atom, +k: Fl.Atom, +x: Fl.Atom, +v0: Fl.Atom, +A: Fl.Val, +hb: Sa.Is(g, b, A), +ta: Q.T(Fl.Val.is_term(A)), +t: Q.T(Fl.Val.skips(Fl.Atom.is_nil(k), Maybe.default(&2, Fl.Val, Fl.Atom.val(g, b), Fl.Val.nil{}), Fl.Atom.val(g, x)))) -> Q.T(E.Fine.put(g, b, k, x, v0)):
  +sk = Fl.Val.skips(Fl.Atom.is_nil(k), Maybe.default(&2, Fl.Val, Fl.Atom.val(g, b), Fl.Val.nil{}), Fl.Atom.val(g, x))
  K.and.i(Fl.Atom.is_term(g, b), Fl.Atom.is_term(g, v0) || sk, term.is(g, b, A, hb, ta), E.or.r(Fl.Atom.is_term(g, v0), sk, t))

# the step of the write is fine, or the old code goes wrong
def Fine(+g: Fl.Val, +b: Fl.Atom, +k: Fl.Atom, +x: Fl.Atom, +v0: Fl.Atom, +L: E.Mv(), +V: Fl.Val) -> Data:
  Gc.Alt(Q.T(E.Fine.put(g, b, k, x, v0)), K.P2({Fl.Val.is_term(V) == False{} : Bool}, Hp.Ex(Fl.Val, +o => {L == Some{o} : E.Mv()})))

def fine.of(z: Bool, L: E.Mv(), +g: Fl.Val, +b: Fl.Atom, +k: Fl.Atom, +x: Fl.Atom, +v0: Fl.Atom, +A: Fl.Val, +V: Fl.Val, +hb: Sa.Is(g, b, A), +hv: Sa.Is(g, v0, V), +ta: Q.T(Fl.Val.is_term(A)), q: {Fl.Val.is_term(V) == z : Bool}, t: Q.T(Fl.Found.is_none(Some{Fl.Val.if(L, L)})) -> Q.T(Fl.Val.skips(Fl.Atom.is_nil(k), Maybe.default(&2, Fl.Val, Fl.Atom.val(g, b), Fl.Val.nil{}), Fl.Atom.val(g, x)))) -> Fine(g, b, k, x, v0, L, V):
  match z L:
    case True{} _:
      Inl{E.fine.put(g, b, k, x, v0, term.is(g, b, A, hb, ta), term.is(g, v0, V, hv, q))}
    case False{} None{}:
      Inl{fine.skips(g, b, k, x, v0, A, hb, ta, t({==}))}
    case False{} Some{+o}:
      Inr{(q, (o, {==}))}

def read.none(+p: Js.Twin, +h: Fl.Code, +e0: Fl.Code, ihe: Sa.Ih(p, e0), +b: Fl.Atom, +k: Fl.Atom, +x: Fl.Atom, +a2: Fl.Atom, +f: Fl.Code, +d1: Fl.Code, +d2: Fl.Code, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +inv: Kn.Inv(ls, m, ks, e, g), +A: Fl.Val, +X: Fl.Val, +hb: Sa.Is(g, b, A), +hk: Q.T(Fl.Atom.is_nil(k)), +hx: Sa.Is(g, x, X), +ha2: Sa.Is(g, a2, A), +ta: Q.T(Fl.Val.is_term(A)), +no: {Fl.Val.size(A) == None{} : E.Mv()}, +h2: Q.T(Rc.Same.code(e0, Rc.Mode.same{}, d2, ls, m, ks))) -> Rn.Seg(p, St.At(e0, e, F), St.At(Fl.Code.at{b, k, x, d1, Fl.Code.len{a2, f, d2}}, g, F)):
  Rn.new.do(p, St.At(e0, e, F), Fl.State{Fl.Code.at{b, k, x, d1, Fl.Code.len{a2, f, d2}}, g, F}, {==}, {==}, term.is(g, b, A, hb, ta), (%at.near(Js.Mid(p), g, F, b, k, x, d1, Fl.Code.len{a2, f, d2}, A, X, None{}, hb, hk, hx, no) : Rn.Seg(p, St.At(e0, e, F), _);
    Rn.new.do(p, St.At(e0, e, F), Fl.State{Fl.Code.len{a2, f, d2}, g, F}, {==}, {==}, term.is(g, a2, A, ha2, ta), (%len.step(Js.Mid(p), g, F, a2, f, d2, A, None{}, ha2, no) : Rn.Seg(p, St.At(e0, e, F), _);
      ihe(Rc.Mode.same{}, d2, ls, m, ks, e, g, F, St.At(d2, g, F), h2, ({==}, inv))))))

def read.num(+p: Js.Twin, +h: Fl.Code, ihh: Sa.Ih(p, h), +b: Fl.Atom, +k: Fl.Atom, +x: Fl.Atom, +a2: Fl.Atom, +f: Fl.Code, +d1: Fl.Code, +d2: Fl.Code, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +inv: Kn.Inv(ls, m, ks, e, g), +A: Fl.Val, +y: U32, +hb: Sa.Is(g, b, A), +hk: Q.T(Fl.Atom.is_nil(k)), +hx: Sa.Is(g, x, Sa.Num(y)), +ha2: Sa.Is(g, a2, A), +ta: Q.T(Fl.Val.is_term(A)), +N: U32, +hs: {Fl.Val.size(A) == Some{Sa.Num(N)} : E.Mv()}, +h1: Q.T(Rc.Same.code(h, Rc.Mode.wrap{Rc.Wrap.start(None{}, b, x, List.length(&2, Maybe<&2, Nat>, ls), f, Rc.Levels.more(ls, 1n, m), 1n+m)}, d1, Rc.Levels.add(ls, None{}), m, ks))) -> Rn.Seg(p, St.At(h, Fl.Val.snoc(e, Sa.Num(N)), F), St.At(Fl.Code.at{b, k, x, d1, Fl.Code.len{a2, f, d2}}, g, F)):
  Rn.new.do(p, St.At(h, Fl.Val.snoc(e, Sa.Num(N)), F), Fl.State{Fl.Code.at{b, k, x, d1, Fl.Code.len{a2, f, d2}}, g, F}, {==}, {==}, term.is(g, b, A, hb, ta), (%at.near(Js.Mid(p), g, F, b, k, x, d1, Fl.Code.len{a2, f, d2}, A, Sa.Num(y), Some{Sa.Num(N)}, hb, hk, hx, hs) : Rn.Seg(p, St.At(h, Fl.Val.snoc(e, Sa.Num(N)), F), _);
        after(p, h, ihh, None{}, b, x, f, d1, a2, d2, ls, m, ks, e, g, F, inv, A, N, y, Fl.Val.nil{}, (hb, (hx, (hs, Unit{}))), hs, ha2, ta, h1)))

def read.some(+p: Js.Twin, +h: Fl.Code, ihh: Sa.Ih(p, h), +b: Fl.Atom, +k: Fl.Atom, +x: Fl.Atom, +a2: Fl.Atom, +f: Fl.Code, +d1: Fl.Code, +d2: Fl.Code, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +inv: Kn.Inv(ls, m, ks, e, g), +A: Fl.Val, +X: Fl.Val, +hb: Sa.Is(g, b, A), +hk: Q.T(Fl.Atom.is_nil(k)), +hx: Sa.Is(g, x, X), +ha2: Sa.Is(g, a2, A), +ta: Q.T(Fl.Val.is_term(A)), +N: U32, +hs: {Fl.Val.size(A) == Some{Sa.Num(N)} : E.Mv()}, +h1: Q.T(Rc.Same.code(h, Rc.Mode.wrap{Rc.Wrap.start(None{}, b, x, List.length(&2, Maybe<&2, Nat>, ls), f, Rc.Levels.more(ls, 1n, m), 1n+m)}, d1, Rc.Levels.add(ls, None{}), m, ks)), z: Gc.Alt({E.Val.is_num(X) == False{} : Bool}, Hp.Ex(U32, +y => {X == Sa.Num(y) : Fl.Val}))) -> Rn.Seg(p, St.At(h, Fl.Val.snoc(e, Sa.Num(N)), F), St.At(Fl.Code.at{b, k, x, d1, Fl.Code.len{a2, f, d2}}, g, F)):
  match z:
    case Inl{nn}:
      enter(p, h, ihh, None{}, b, x, f, d1, ls, m, ks, e, g, F, inv, A, N, X, Fl.Val.nil{}, (hb, (hx, (hs, Unit{}))), St.At(Fl.Code.at{b, k, x, d1, Fl.Code.len{a2, f, d2}}, g, F), h1, Inr{Inr{Inl{nn}}})
    case Inr{Tuple{+y, u}}:
      read.num(p, h, ihh, b, k, x, a2, f, d1, d2, ls, m, ks, e, g, F, inv, A, y, hb, hk, (%u : Sa.Is(g, x, _); hx), ha2, ta, N, hs, h1)

def read.size(+p: Js.Twin, +h: Fl.Code, +e0: Fl.Code, ihh: Sa.Ih(p, h), ihe: Sa.Ih(p, e0), +b: Fl.Atom, +k: Fl.Atom, +x: Fl.Atom, +a2: Fl.Atom, +f: Fl.Code, +d1: Fl.Code, +d2: Fl.Code, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +inv: Kn.Inv(ls, m, ks, e, g), +A: Fl.Val, +X: Fl.Val, +hb: Sa.Is(g, b, A), +hk: Q.T(Fl.Atom.is_nil(k)), +hx: Sa.Is(g, x, X), +ha2: Sa.Is(g, a2, A), +ta: Q.T(Fl.Val.is_term(A)), +h1: Q.T(Rc.Same.code(h, Rc.Mode.wrap{Rc.Wrap.start(None{}, b, x, List.length(&2, Maybe<&2, Nat>, ls), f, Rc.Levels.more(ls, 1n, m), 1n+m)}, d1, Rc.Levels.add(ls, None{}), m, ks)), +h2: Q.T(Rc.Same.code(e0, Rc.Mode.same{}, d2, ls, m, ks)), z: Tv.Sized(Fl.Val.size(A))) -> Rn.Seg(p, Wr.Found(Fl.Val.size(A), h, e0, e, F), St.At(Fl.Code.at{b, k, x, d1, Fl.Code.len{a2, f, d2}}, g, F)):
  match z:
    case Inl{+no}:
      %Equal.sym(E.Mv(), Fl.Val.size(A), None{}, no) : Rn.Seg(p, Wr.Found(_, h, e0, e, F), St.At(Fl.Code.at{b, k, x, d1, Fl.Code.len{a2, f, d2}}, g, F))
      read.none(p, h, e0, ihe, b, k, x, a2, f, d1, d2, ls, m, ks, e, g, F, inv, A, X, hb, hk, hx, ha2, ta, no, h2)
    case Inr{Tuple{+N, hs0}}:
      +hs = {hs0 : {Fl.Val.size(A) == Some{Sa.Num(N)} : E.Mv()}}
      %Equal.sym(E.Mv(), Fl.Val.size(A), Some{Sa.Num(N)}, hs) : Rn.Seg(p, Wr.Found(_, h, e0, e, F), St.At(Fl.Code.at{b, k, x, d1, Fl.Code.len{a2, f, d2}}, g, F))
      read.some(p, h, ihh, b, k, x, a2, f, d1, d2, ls, m, ks, e, g, F, inv, A, X, hb, hk, hx, ha2, ta, N, hs, h1, num.case(X))

def read(+p: Js.Twin, +h: Fl.Code, +e0: Fl.Code, ihh: Sa.Ih(p, h), ihe: Sa.Ih(p, e0), +a: Fl.Atom, +b: Fl.Atom, +k: Fl.Atom, +x: Fl.Atom, +a2: Fl.Atom, +f: Fl.Code, +d1: Fl.Code, +d2: Fl.Code, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +inv: Kn.Inv(ls, m, ks, e, g), +A: Fl.Val, +X: Fl.Val, +hb: Sa.Is(g, b, A), +hk: Q.T(Fl.Atom.is_nil(k)), +hx: Sa.Is(g, x, X), +ha2: Sa.Is(g, a2, A), +ha: Sa.Is(e, a, A), +h1: Q.T(Rc.Same.code(h, Rc.Mode.wrap{Rc.Wrap.start(None{}, b, x, List.length(&2, Maybe<&2, Nat>, ls), f, Rc.Levels.more(ls, 1n, m), 1n+m)}, d1, Rc.Levels.add(ls, None{}), m, ks)), +h2: Q.T(Rc.Same.code(e0, Rc.Mode.same{}, d2, ls, m, ks))) -> Rn.Seg(p, St.At(Fl.Code.len{a, h, e0}, e, F), St.At(Fl.Code.at{b, k, x, d1, Fl.Code.len{a2, f, d2}}, g, F)):
  Rn.old.do(p, Fl.State{Fl.Code.len{a, h, e0}, e, F}, St.At(Fl.Code.at{b, k, x, d1, Fl.Code.len{a2, f, d2}}, g, F), +fi => (%len.step(Js.Raw(p), e, F, a, h, e0, A, Fl.Val.size(A), ha, {==}) : Rn.Seg(p, _, St.At(Fl.Code.at{b, k, x, d1, Fl.Code.len{a2, f, d2}}, g, F));
    read.size(p, h, e0, ihh, ihe, b, k, x, a2, f, d1, d2, ls, m, ks, e, g, F, inv, A, X, hb, hk, hx, ha2, term.un(e, a, A, ha, fi), h1, h2, Tv.sized(A))))

def write.none(+p: Js.Twin, +h: Fl.Code, +e0: Fl.Code, ihe: Sa.Ih(p, e0), +b: Fl.Atom, +k: Fl.Atom, +x: Fl.Atom, +v0: Fl.Atom, +a2: Fl.Atom, +f: Fl.Code, +d1: Fl.Code, +d2: Fl.Code, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +inv: Kn.Inv(ls, m, ks, e, g), +A: Fl.Val, +X: Fl.Val, +V: Fl.Val, +hb: Sa.Is(g, b, A), +hk: Q.T(Fl.Atom.is_nil(k)), +hx: Sa.Is(g, x, X), +hv: Sa.Is(g, v0, V), +ha2: Sa.Is(g, a2, A), +ta: Q.T(Fl.Val.is_term(A)), +no: {Fl.Val.size(A) == None{} : E.Mv()}, +h2: Q.T(Rc.Same.code(e0, Rc.Mode.same{}, d2, ls, m, ks))) -> Rn.Seg(p, St.At(e0, e, F), St.At(Fl.Code.put{b, k, x, v0, d1, Fl.Code.len{a2, f, d2}}, g, F)):
  Rn.new.do(p, St.At(e0, e, F), Fl.State{Fl.Code.put{b, k, x, v0, d1, Fl.Code.len{a2, f, d2}}, g, F}, {==}, {==}, fine.skips(g, b, k, x, v0, A, hb, ta, skips.near(g, b, k, x, A, X, None{}, hb, hk, hx, no, {==})), (%put.near(Js.Mid(p), g, F, b, k, x, v0, d1, Fl.Code.len{a2, f, d2}, A, X, V, None{}, hb, hk, hx, hv, no) : Rn.Seg(p, St.At(e0, e, F), _);
    Rn.new.do(p, St.At(e0, e, F), Fl.State{Fl.Code.len{a2, f, d2}, g, F}, {==}, {==}, term.is(g, a2, A, ha2, ta), (%len.step(Js.Mid(p), g, F, a2, f, d2, A, None{}, ha2, no) : Rn.Seg(p, St.At(e0, e, F), _);
      ihe(Rc.Mode.same{}, d2, ls, m, ks, e, g, F, St.At(d2, g, F), h2, ({==}, inv))))))

def write.go(+p: Js.Twin, +h: Fl.Code, ihh: Sa.Ih(p, h), +b: Fl.Atom, +k: Fl.Atom, +x: Fl.Atom, +v0: Fl.Atom, +a2: Fl.Atom, +f: Fl.Code, +d1: Fl.Code, +d2: Fl.Code, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +inv: Kn.Inv(ls, m, ks, e, g), +A: Fl.Val, +y: U32, +V: Fl.Val, +hb: Sa.Is(g, b, A), +hk: Q.T(Fl.Atom.is_nil(k)), +hx: Sa.Is(g, x, Sa.Num(y)), +hv: Sa.Is(g, v0, V), +ha2: Sa.Is(g, a2, A), +ta: Q.T(Fl.Val.is_term(A)), +N: U32, +hs: {Fl.Val.size(A) == Some{Sa.Num(N)} : E.Mv()}, +h1: Q.T(Rc.Same.code(h, Rc.Mode.wrap{Rc.Wrap.start(Some{v0}, b, x, List.length(&2, Maybe<&2, Nat>, ls), f, Rc.Levels.more(ls, 1n, m), 1n+m)}, d1, Rc.Levels.add(ls, None{}), m, ks)), z: Fine(g, b, k, x, v0, Sa.Lookv(q4(A, N, Sa.Num(y), V), y), V)) -> Rn.Seg(p, St.At(h, Fl.Val.snoc(e, Sa.Num(N)), F), St.At(Fl.Code.put{b, k, x, v0, d1, Fl.Code.len{a2, f, d2}}, g, F)):
  match z:
    case Inl{+fi}:
      Rn.new.do(p, St.At(h, Fl.Val.snoc(e, Sa.Num(N)), F), Fl.State{Fl.Code.put{b, k, x, v0, d1, Fl.Code.len{a2, f, d2}}, g, F}, {==}, {==}, fi, (%put.near(Js.Mid(p), g, F, b, k, x, v0, d1, Fl.Code.len{a2, f, d2}, A, Sa.Num(y), V, Some{Sa.Num(N)}, hb, hk, hx, hv, hs) : Rn.Seg(p, St.At(h, Fl.Val.snoc(e, Sa.Num(N)), F), _);
        after(p, h, ihh, Some{v0}, b, x, f, d1, a2, d2, ls, m, ks, e, g, F, inv, A, N, y, V, (hb, (hx, (hs, hv))), hs, ha2, ta, h1)))
    case Inr{Tuple{+nt, th}}:
      enter(p, h, ihh, Some{v0}, b, x, f, d1, ls, m, ks, e, g, F, inv, A, N, Sa.Num(y), V, (hb, (hx, (hs, hv))), St.At(Fl.Code.put{b, k, x, v0, d1, Fl.Code.len{a2, f, d2}}, g, F), h1, Inr{Inr{Inr{(Unit{}, (nt, (y, ({==}, th))))}}})

def write.num(+p: Js.Twin, +h: Fl.Code, ihh: Sa.Ih(p, h), +b: Fl.Atom, +k: Fl.Atom, +x: Fl.Atom, +v0: Fl.Atom, +a2: Fl.Atom, +f: Fl.Code, +d1: Fl.Code, +d2: Fl.Code, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +inv: Kn.Inv(ls, m, ks, e, g), +A: Fl.Val, +y: U32, +V: Fl.Val, +hb: Sa.Is(g, b, A), +hk: Q.T(Fl.Atom.is_nil(k)), +hx: Sa.Is(g, x, Sa.Num(y)), +hv: Sa.Is(g, v0, V), +ha2: Sa.Is(g, a2, A), +ta: Q.T(Fl.Val.is_term(A)), +N: U32, +hs: {Fl.Val.size(A) == Some{Sa.Num(N)} : E.Mv()}, +h1: Q.T(Rc.Same.code(h, Rc.Mode.wrap{Rc.Wrap.start(Some{v0}, b, x, List.length(&2, Maybe<&2, Nat>, ls), f, Rc.Levels.more(ls, 1n, m), 1n+m)}, d1, Rc.Levels.add(ls, None{}), m, ks))) -> Rn.Seg(p, St.At(h, Fl.Val.snoc(e, Sa.Num(N)), F), St.At(Fl.Code.put{b, k, x, v0, d1, Fl.Code.len{a2, f, d2}}, g, F)):
  write.go(p, h, ihh, b, k, x, v0, a2, f, d1, d2, ls, m, ks, e, g, F, inv, A, y, V, hb, hk, hx, hv, ha2, ta, N, hs, h1, fine.of(Fl.Val.is_term(V), Sa.Lookv(q4(A, N, Sa.Num(y), V), y), g, b, k, x, v0, A, V, hb, hv, ta, {==}, t => skips.near(g, b, k, x, A, Sa.Num(y), Some{Sa.Num(N)}, hb, hk, hx, hs, t)))

def write.some(+p: Js.Twin, +h: Fl.Code, ihh: Sa.Ih(p, h), +b: Fl.Atom, +k: Fl.Atom, +x: Fl.Atom, +v0: Fl.Atom, +a2: Fl.Atom, +f: Fl.Code, +d1: Fl.Code, +d2: Fl.Code, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +inv: Kn.Inv(ls, m, ks, e, g), +A: Fl.Val, +X: Fl.Val, +V: Fl.Val, +hb: Sa.Is(g, b, A), +hk: Q.T(Fl.Atom.is_nil(k)), +hx: Sa.Is(g, x, X), +hv: Sa.Is(g, v0, V), +ha2: Sa.Is(g, a2, A), +ta: Q.T(Fl.Val.is_term(A)), +N: U32, +hs: {Fl.Val.size(A) == Some{Sa.Num(N)} : E.Mv()}, +h1: Q.T(Rc.Same.code(h, Rc.Mode.wrap{Rc.Wrap.start(Some{v0}, b, x, List.length(&2, Maybe<&2, Nat>, ls), f, Rc.Levels.more(ls, 1n, m), 1n+m)}, d1, Rc.Levels.add(ls, None{}), m, ks)), z: Gc.Alt({E.Val.is_num(X) == False{} : Bool}, Hp.Ex(U32, +y => {X == Sa.Num(y) : Fl.Val}))) -> Rn.Seg(p, St.At(h, Fl.Val.snoc(e, Sa.Num(N)), F), St.At(Fl.Code.put{b, k, x, v0, d1, Fl.Code.len{a2, f, d2}}, g, F)):
  match z:
    case Inl{nn}:
      enter(p, h, ihh, Some{v0}, b, x, f, d1, ls, m, ks, e, g, F, inv, A, N, X, V, (hb, (hx, (hs, hv))), St.At(Fl.Code.put{b, k, x, v0, d1, Fl.Code.len{a2, f, d2}}, g, F), h1, Inr{Inr{Inl{nn}}})
    case Inr{Tuple{+y, u}}:
      write.num(p, h, ihh, b, k, x, v0, a2, f, d1, d2, ls, m, ks, e, g, F, inv, A, y, V, hb, hk, (%u : Sa.Is(g, x, _); hx), hv, ha2, ta, N, hs, h1)

def write.size(+p: Js.Twin, +h: Fl.Code, +e0: Fl.Code, ihh: Sa.Ih(p, h), ihe: Sa.Ih(p, e0), +b: Fl.Atom, +k: Fl.Atom, +x: Fl.Atom, +v0: Fl.Atom, +a2: Fl.Atom, +f: Fl.Code, +d1: Fl.Code, +d2: Fl.Code, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +inv: Kn.Inv(ls, m, ks, e, g), +A: Fl.Val, +X: Fl.Val, +V: Fl.Val, +hb: Sa.Is(g, b, A), +hk: Q.T(Fl.Atom.is_nil(k)), +hx: Sa.Is(g, x, X), +hv: Sa.Is(g, v0, V), +ha2: Sa.Is(g, a2, A), +ta: Q.T(Fl.Val.is_term(A)), +h1: Q.T(Rc.Same.code(h, Rc.Mode.wrap{Rc.Wrap.start(Some{v0}, b, x, List.length(&2, Maybe<&2, Nat>, ls), f, Rc.Levels.more(ls, 1n, m), 1n+m)}, d1, Rc.Levels.add(ls, None{}), m, ks)), +h2: Q.T(Rc.Same.code(e0, Rc.Mode.same{}, d2, ls, m, ks)), z: Tv.Sized(Fl.Val.size(A))) -> Rn.Seg(p, Wr.Found(Fl.Val.size(A), h, e0, e, F), St.At(Fl.Code.put{b, k, x, v0, d1, Fl.Code.len{a2, f, d2}}, g, F)):
  match z:
    case Inl{+no}:
      %Equal.sym(E.Mv(), Fl.Val.size(A), None{}, no) : Rn.Seg(p, Wr.Found(_, h, e0, e, F), St.At(Fl.Code.put{b, k, x, v0, d1, Fl.Code.len{a2, f, d2}}, g, F))
      write.none(p, h, e0, ihe, b, k, x, v0, a2, f, d1, d2, ls, m, ks, e, g, F, inv, A, X, V, hb, hk, hx, hv, ha2, ta, no, h2)
    case Inr{Tuple{+N, hs0}}:
      +hs = {hs0 : {Fl.Val.size(A) == Some{Sa.Num(N)} : E.Mv()}}
      %Equal.sym(E.Mv(), Fl.Val.size(A), Some{Sa.Num(N)}, hs) : Rn.Seg(p, Wr.Found(_, h, e0, e, F), St.At(Fl.Code.put{b, k, x, v0, d1, Fl.Code.len{a2, f, d2}}, g, F))
      write.some(p, h, ihh, b, k, x, v0, a2, f, d1, d2, ls, m, ks, e, g, F, inv, A, X, V, hb, hk, hx, hv, ha2, ta, N, hs, h1, num.case(X))

def write(+p: Js.Twin, +h: Fl.Code, +e0: Fl.Code, ihh: Sa.Ih(p, h), ihe: Sa.Ih(p, e0), +a: Fl.Atom, +b: Fl.Atom, +k: Fl.Atom, +x: Fl.Atom, +v0: Fl.Atom, +a2: Fl.Atom, +f: Fl.Code, +d1: Fl.Code, +d2: Fl.Code, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +inv: Kn.Inv(ls, m, ks, e, g), +A: Fl.Val, +X: Fl.Val, +V: Fl.Val, +hb: Sa.Is(g, b, A), +hk: Q.T(Fl.Atom.is_nil(k)), +hx: Sa.Is(g, x, X), +hv: Sa.Is(g, v0, V), +ha2: Sa.Is(g, a2, A), +ha: Sa.Is(e, a, A), +h1: Q.T(Rc.Same.code(h, Rc.Mode.wrap{Rc.Wrap.start(Some{v0}, b, x, List.length(&2, Maybe<&2, Nat>, ls), f, Rc.Levels.more(ls, 1n, m), 1n+m)}, d1, Rc.Levels.add(ls, None{}), m, ks)), +h2: Q.T(Rc.Same.code(e0, Rc.Mode.same{}, d2, ls, m, ks))) -> Rn.Seg(p, St.At(Fl.Code.len{a, h, e0}, e, F), St.At(Fl.Code.put{b, k, x, v0, d1, Fl.Code.len{a2, f, d2}}, g, F)):
  Rn.old.do(p, Fl.State{Fl.Code.len{a, h, e0}, e, F}, St.At(Fl.Code.put{b, k, x, v0, d1, Fl.Code.len{a2, f, d2}}, g, F), +fi => (%len.step(Js.Raw(p), e, F, a, h, e0, A, Fl.Val.size(A), ha, {==}) : Rn.Seg(p, _, St.At(Fl.Code.put{b, k, x, v0, d1, Fl.Code.len{a2, f, d2}}, g, F));
    write.size(p, h, e0, ihh, ihe, b, k, x, v0, a2, f, d1, d2, ls, m, ks, e, g, F, inv, A, X, V, hb, hk, hx, hv, ha2, term.un(e, a, A, ha, fi), h1, h2, Tv.sized(A))))

