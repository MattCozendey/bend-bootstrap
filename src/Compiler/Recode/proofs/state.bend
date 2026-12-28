# recode: where the walk is, and the runs of both codes there
# ==========================================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Select/proofs/join_env.bend as E
import ../../Select/proofs/join_sym.bend as Y
import ../../Select/proofs/tree_view.bend as Tv
import ../impl.bend as Rc
import ./twin.bend as Js
import ./know.bend as Kn
import ./eq.bend as Q
import ./run.bend as Rn
import ./step.bend as St

def Num(+x: U32) -> Fl.Val:
  Fl.Val.u32{x}

def Is(+e: Fl.Val, +a: Fl.Atom, +x: Fl.Val) -> Data:
  {Fl.Atom.val(e, a) == Some{x} : E.Mv()}

# the size less 1, and the index
def Less1(+N: U32) -> U32:
  U32.sub(N, 1)

def Ix(+y: U32, +N: U32) -> U32:
  U32.and(y, Less1(N))

# After the size of the array
# ---------------------------

# the values of the array, its size, the index and what is written
type Vals4 is Data:
  Vals4{A: Fl.Val, N: U32, X: Fl.Val, V: Fl.Val}

def Lookv(+q: Vals4, +y: U32) -> E.Mv():
  match q:
    case Vals4{+A, +N, X, V}:
      Fl.Val.look(A, U32.to_nat(N), U32.to_nat(Ix(y, N)))

def Write(+q: Vals4, +y: U32) -> E.Mv():
  match q:
    case Vals4{+A, +N, X, +V}:
      Fl.Val.write(A, U32.to_nat(N), U32.to_nat(Ix(y, N)), V)

# what the step of the new code gives, when there is an element
def Res(v: Maybe<&2, Fl.Atom>, +q: Vals4, +y: U32) -> E.Mv():
  match v:
    case None{}:
      Lookv(q, y)
    case Some{_}:
      Write(q, y)

def Index(+q: Vals4) -> Fl.Val:
  match q:
    case Vals4{A, N, X, V}:
      X

def Written(+q: Vals4) -> Fl.Val:
  match q:
    case Vals4{A, N, X, V}:
      V

def Sub(s: Maybe<&2, Nat>, +e: Fl.Val, +N: U32) -> Data:
  match s:
    case Some{+j}:
      Is(e, Fl.Atom.loc{j}, Num(Less1(N)))
    case None{}:
      Unit

def And(i: Maybe<&2, Nat>, +e: Fl.Val, +X: Fl.Val, +N: U32) -> Data:
  match i:
    case Some{+j}:
      Hp.Ex(U32, +y => K.P2({X == Num(y) : Fl.Val}, Is(e, Fl.Atom.loc{j}, Num(Ix(y, N)))))
    case None{}:
      Unit

def Put(v: Maybe<&2, Fl.Atom>, +g: Fl.Val, +V: Fl.Val) -> Data:
  match v:
    case Some{+b}:
      Is(g, b, V)
    case None{}:
      Unit

# the old code has the values e, and the new one those of g before its step
def New(q: Vals4, +v: Maybe<&2, Fl.Atom>, +a: Fl.Atom, +x: Fl.Atom, +g: Fl.Val) -> Data:
  match q:
    case Vals4{+A, +N, +X, +V}:
      K.P2(Is(g, a, A), K.P2(Is(g, x, X), K.P2({Fl.Val.size(A) == Some{Num(N)} : E.Mv()}, Put(v, g, V))))

def Old(q: Vals4, +n: Nat, +s: Maybe<&2, Nat>, +i: Maybe<&2, Nat>, +l: Nat, +e: Fl.Val) -> Data:
  match q:
    case Vals4{+A, +N, +X, +V}:
      K.P2({Fl.Val.length(e) == l : Nat}, K.P2(Is(e, Fl.Atom.loc{n}, Num(N)), K.P2(Sub(s, e, N), And(i, e, X, N))))

# no element: after the old code has read it (got), only the write gives nothing
def Gone(got: Bool, v: Maybe<&2, Fl.Atom>, +q: Vals4, +y: U32) -> Data:
  match got:
    case False{}:
      {Fl.Val.if(Lookv(q, y), Res(v, q, y)) == None{} : E.Mv()}
    case True{}:
      {Res(v, q, y) == None{} : E.Mv()}

def Writes(v: Maybe<&2, Fl.Atom>) -> Data:
  match v:
    case Some{_}:
      Unit
    case None{}:
      Empty

# an element is there
def There(+q: Vals4, +y: U32) -> Data:
  Hp.Ex(Fl.Val, +o => {Lookv(q, y) == Some{o} : E.Mv()})

# the step of the new code gave w
def Hit(+v: Maybe<&2, Fl.Atom>, +q: Vals4, +d: Fl.Code, +g: Fl.Val, +F: Y.Frs(), +t: Fl.Step) -> Data:
  Hp.Ex(U32, +y => Hp.Ex(Fl.Val, +w => K.P2({Index(q) == Num(y) : Fl.Val}, K.P2({Res(v, q, y) == Some{w} : E.Mv()}, K.P2(There(q, y), {t == St.At(d, Fl.Val.snoc(g, w), F) : Fl.Step})))))

# it gave nothing: the new code goes as the old one
def Miss(+v: Maybe<&2, Fl.Atom>, +got: Bool, +q: Vals4, +f: Fl.Code, +zs: Rc.Levels(), +z: Nat, +ks: Rc.Seens(), +e: Fl.Val, +F: Y.Frs(), +t: Fl.Step) -> Data:
  Hp.Ex(U32, +y => Hp.Ex(Fl.Val, +g => K.P2({Index(q) == Num(y) : Fl.Val}, K.P2(Gone(got, v, q, y), K.P2(Kn.Inv(zs, z, ks, e, g), {t == St.At(f, g, F) : Fl.Step})))))

# the old code goes wrong: at the index, or when it writes what is no term
def Bad(+v: Maybe<&2, Fl.Atom>, +q: Vals4) -> Data:
  Gc.Alt({E.Val.is_num(Index(q)) == False{} : Bool}, K.P2(Writes(v), K.P2({Fl.Val.is_term(Written(q)) == False{} : Bool}, Hp.Ex(U32, +y => K.P2({Index(q) == Num(y) : Fl.Val}, There(q, y))))))

def Out(+v: Maybe<&2, Fl.Atom>, +got: Bool, +q: Vals4, +d: Fl.Code, +f: Fl.Code, +zs: Rc.Levels(), +z: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +t: Fl.Step) -> Data:
  Gc.Alt(Hit(v, q, d, g, F, t), Gc.Alt(Miss(v, got, q, f, zs, z, ks, e, F, t), Bad(v, q)))

def Wrapped(w: Rc.Wrap, +d: Fl.Code, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +t: Fl.Step) -> Data:
  match w:
    case Rc.Wrap{+v, +got, +a, +x, +n, +s, +i, +l, +f, +zs, +z}:
      Hp.Ex(Vals4, +q => K.P2(Kn.Inv(ls, m, ks, e, g), K.P2(New(q, v, a, x, g), K.P2(Old(q, n, s, i, l, e), Out(v, got, q, d, f, zs, z, ks, e, g, F, t)))))

def Rel(t: Rc.Mode, +d: Fl.Code, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +s: Fl.Step) -> Data:
  match t:
    case Rc.Mode.same{}:
      K.P2({s == St.At(d, g, F) : Fl.Step}, Kn.Inv(ls, m, ks, e, g))
    case Rc.Mode.wrap{w}:
      Wrapped(w, d, ls, m, ks, e, g, F, s)

# the walk from the code c
def Ih(+p: Js.Twin, +c: Fl.Code) -> Type:
  @+t: Rc.Mode -> @+d: Fl.Code -> @+ls: Rc.Levels() -> @+m: Nat -> @+ks: Rc.Seens() -> @+e: Fl.Val -> @+g: Fl.Val -> @+F: Y.Frs() -> @+s: Fl.Step ->
    @+h: Q.T(Rc.Same.code(c, t, d, ls, m, ks)) -> @+i: Rel(t, d, ls, m, ks, e, g, F, s) -> Rn.Seg(p, St.At(c, e, F), s)

def go(-p: Js.Twin, +c: Fl.Code, +c2: Fl.Code, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), ih: Ih(p, c), +h: Q.T(Rc.Same.code(c, Rc.Mode.same{}, c2, ls, m, ks))) -> St.Go(p, c, c2, ls, m, ks):
  +e => +g => +F => +i => ih(Rc.Mode.same{}, c2, ls, m, ks, e, g, F, St.At(c2, g, F), h, ({==}, i))
