# The steps of Machine/proofs/bulk_spec.bend are Rt.slide: the cells
# ===================================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/bulk_spec.bend as B
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/tail.bend as T
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/floats/numbers.bend as Nu
import ../../Code/impl.bend as Cd
import ./rel.bend as Re
import ./state.bend as St
import ./refs.bend as Rf
import ./cells.bend as Ce
import ./slide_spec.bend as Ss
import ./slide_word.bend as Sw

def Ws() -> Data:
  List<&2, Nt.Wd>

def Mb() -> Data:
  Maybe<&2, Mm.Buffers>

# The words that are not in the way
# ---------------------------------

def Is.out(+b: U32, +o: U32, +j: Nat, +d: Nat) -> Bool:
  Bool.or(Bool.not(U32.is_eq(b, 1)), Bool.or(Nat.is_lt(U32.to_nat(o), Nat.double(j)), Nat.is_le(Nat.double(Nat.add(d, j)), U32.to_nat(o))))

# three ways to be out
def Way(+b: U32, +o: U32, +lo: Nat, +hi: Nat) -> Data:
  Either<&2, &2, {U32.is_eq(b, 1) == False{} : Bool}, Either<&2, &2, Li.Le(1n+U32.to_nat(o), lo), Li.Le(hi, U32.to_nat(o))>>

def way.if(z1: Bool, z2: Bool, z3: Bool, +b: U32, +o: U32, +lo: Nat, +hi: Nat, e1: {U32.is_eq(b, 1) == z1 : Bool}, e2: {Nat.is_lt(U32.to_nat(o), lo) == z2 : Bool}, e3: {Nat.is_le(hi, U32.to_nat(o)) == z3 : Bool},
  h: {Bool.or(Bool.not(z1), Bool.or(z2, z3)) == True{} : Bool}) -> Way(b, o, lo, hi):
  match z1 z2 z3:
    case False{} _ _:
      Inl{e1}
    case True{} True{} _:
      Inr{Inl{K.lt.le(U32.to_nat(o), lo, e2)}}
    case True{} False{} True{}:
      Inr{Inr{e3}}
    case True{} False{} False{}:
      K.ff(Way(b, o, lo, hi), h)

def way(+b: U32, +o: U32, +j: Nat, +d: Nat, h: {Is.out(b, o, j, d) == True{} : Bool}) -> Way(b, o, Nat.double(j), Nat.double(Nat.add(d, j))):
  way.if(U32.is_eq(b, 1), Nat.is_lt(U32.to_nat(o), Nat.double(j)), Nat.is_le(Nat.double(Nat.add(d, j)), U32.to_nat(o)), b, o, Nat.double(j), Nat.double(Nat.add(d, j)), {==}, {==}, {==}, h)

def out(+b: U32, +o: U32, +j: Nat, +d: Nat, h: Way(b, o, Nat.double(j), Nat.double(Nat.add(d, j)))) -> {Is.out(b, o, j, d) == True{} : Bool}:
  match h:
    case Inl{e}:
      %Equal.sym(Bool, U32.is_eq(b, 1), False{}, e) : {Bool.or(Bool.not(_), Bool.or(Nat.is_lt(U32.to_nat(o), Nat.double(j)), Nat.is_le(Nat.double(Nat.add(d, j)), U32.to_nat(o)))) == True{} : Bool}
      {==}
    case Inr{Inl{e}}:
      %Equal.sym(Bool, Nat.is_lt(U32.to_nat(o), Nat.double(j)), True{}, K.le.lt(U32.to_nat(o), Nat.double(j), e)) : {Bool.or(Bool.not(U32.is_eq(b, 1)), Bool.or(_, Nat.is_le(Nat.double(Nat.add(d, j)), U32.to_nat(o)))) == True{} : Bool}
      K.or.t(Bool.not(U32.is_eq(b, 1)))
    case Inr{Inr{e}}:
      %Equal.sym(Bool, Nat.is_le(Nat.double(Nat.add(d, j)), U32.to_nat(o)), True{}, e) : {Bool.or(Bool.not(U32.is_eq(b, 1)), Bool.or(Nat.is_lt(U32.to_nat(o), Nat.double(j)), _)) == True{} : Bool}
      %Equal.sym(Bool, Bool.or(Nat.is_lt(U32.to_nat(o), Nat.double(j)), True{}), True{}, K.or.t(Nat.is_lt(U32.to_nat(o), Nat.double(j)))) : {Bool.or(Bool.not(U32.is_eq(b, 1)), _) == True{} : Bool}
      K.or.t(Bool.not(U32.is_eq(b, 1)))

def ne(+o: U32, +k: Nat, +f: Nu.Fits(k), h: {Nat.is_eq(U32.to_nat(o), k) == False{} : Bool}) -> {U32.is_eq(o, Gr.U(k)) == False{} : Bool}:
  %Equal.sym(U32, o, Gr.U(U32.to_nat(o)), Nu.of(o)) : {U32.is_eq(_, Gr.U(k)) == False{} : Bool}
  Equal.trans(Bool, U32.is_eq(Gr.U(U32.to_nat(o)), Gr.U(k)), Nat.is_eq(U32.to_nat(o), k), False{}, Nu.eq(U32.to_nat(o), k, Nu.to.fits(o), f), h)

def apart.b(+b: U32, +i: U32, +o: U32, h: {U32.is_eq(b, 1) == False{} : Bool}) -> {W.Apart(1, i, b, o) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(b, 1), False{}, h) : {Bool.or(Bool.not(_), Bool.not(U32.is_eq(o, i))) == True{} : Bool}
  {==}

def apart.o(+b: U32, +i: U32, +o: U32, h: {U32.is_eq(o, i) == False{} : Bool}) -> {W.Apart(1, i, b, o) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(o, i), False{}, h) : {Bool.or(Bool.not(U32.is_eq(b, 1)), Bool.not(_)) == True{} : Bool}
  K.or.t(Bool.not(U32.is_eq(b, 1)))

# o is not the word k, which is one of the two from lo on
def apart.k(+b: U32, +o: U32, +lo: Nat, +k: Nat, +f: Nu.Fits(k), +a: Li.Le(lo, k), +c: Li.Le(1n+k, 2n+lo), h: Way(b, o, lo, 2n+lo)) -> {W.Apart(1, Gr.U(k), b, o) == True{} : Bool}:
  match h:
    case Inl{e}:
      apart.b(b, Gr.U(k), o, e)
    case Inr{Inl{e}}:
      apart.o(b, Gr.U(k), o, ne(o, k, f, K.lt.ne(U32.to_nat(o), k, K.le.lt(U32.to_nat(o), k, K.le.trans(1n+U32.to_nat(o), lo, k, e, a)))))
    case Inr{Inr{e}}:
      apart.o(b, Gr.U(k), o, ne(o, k, f, Equal.trans(Bool, Nat.is_eq(U32.to_nat(o), k), Nat.is_eq(k, U32.to_nat(o)), False{}, Q.neq.sym(U32.to_nat(o), k), K.lt.ne(k, U32.to_nat(o), K.le.lt(k, U32.to_nat(o), K.le.trans(1n+k, 2n+lo, U32.to_nat(o), c, e))))))

def else.one(+m: Mm.Buffers, +m2: Mm.Buffers, +j: Nat, +l: U32, +h: U32, +f: {N.fits(Nms.n31(), j) == True{} : Bool}, +p: W.Put(m, 1, St.At(j), l, h, m2)) -> Ss.Else(m, m2, j, 1n):
  +b => +o => +u =>
    +w = way(b, o, j, 1n, u)
    W.puts.other(m, 1, St.At(j), l, h, m2, b, o, p,
      (%Equal.sym(U32, St.At(j), Gr.U(Nat.double(j)), St.at.u(j)) : {W.Apart(1, _, b, o) == True{} : Bool};
        apart.k(b, o, Nat.double(j), Nat.double(j), Q.fits.double(j, Nms.n31(), f), K.le.refl(Nat.double(j)), K.le.succ(1n+Nat.double(j), 1n+Nat.double(j), K.le.refl(1n+Nat.double(j))), w)),
      (%Equal.sym(U32, U32.add(St.At(j), 1), Gr.U(1n+Nat.double(j)), St.at.next.u(j)) : {W.Apart(1, _, b, o) == True{} : Bool};
        apart.k(b, o, Nat.double(j), 1n+Nat.double(j), Q.fits.bit(True{}, j, Nms.n31(), f), K.le.succ(Nat.double(j), Nat.double(j), K.le.refl(Nat.double(j))), K.le.refl(2n+Nat.double(j)), w)))

def double.le(a: Nat, b: Nat, h: Li.Le(a, b)) -> Li.Le(Nat.double(a), Nat.double(b)):
  match a b:
    case 0n +b0:
      K.le.of_zero(Nat.double(b0))
    case 1n+p 0n:
      K.ff(Li.Le(2n+Nat.double(p), 0n), h)
    case 1n+p 1n+q:
      double.le(p, q, h)

# out of 1 + d words is out of the first one, and of the d behind it
def way.first(+b: U32, +o: U32, +j: Nat, +d: Nat, h: Way(b, o, Nat.double(j), Nat.double(1n+Nat.add(d, j)))) -> Way(b, o, Nat.double(j), Nat.double(1n+j)):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{Inl{e}}:
      Inr{Inl{e}}
    case Inr{Inr{e}}:
      Inr{Inr{K.le.trans(Nat.double(1n+j), Nat.double(1n+Nat.add(d, j)), U32.to_nat(o), double.le(1n+j, 1n+Nat.add(d, j), K.le.right(d, j)), e)}}

def way.rest(+b: U32, +o: U32, +j: Nat, +d: Nat, h: Way(b, o, Nat.double(j), Nat.double(1n+Nat.add(d, j)))) -> Way(b, o, Nat.double(1n+j), Nat.double(Nat.add(d, 1n+j))):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{Inl{e}}:
      Inr{Inl{K.le.succ(1n+U32.to_nat(o), 1n+Nat.double(j), K.le.succ(1n+U32.to_nat(o), Nat.double(j), e))}}
    case Inr{Inr{e}}:
      Inr{Inr{(%Equal.sym(Nat, Nat.add(d, 1n+j), 1n+Nat.add(d, j), K.add.succ(d, j)) : Li.Le(Nat.double(_), U32.to_nat(o)); e)}}

def else.more(+m: Mm.Buffers, +m1: Mm.Buffers, +m2: Mm.Buffers, +j: Nat, +d: Nat, f: Ss.Else(m, m1, j, 1n), g: Ss.Else(m1, m2, 1n+j, d)) -> Ss.Else(m, m2, j, 1n+d):
  +b => +o => +u =>
    +w = way(b, o, j, 1n+d, u)
    Equal.trans(Maybe<&2, U32>, Me.Read(m2, b, o), Me.Read(m1, b, o), Me.Read(m, b, o), g(b, o, out(b, o, 1n+j, d, way.rest(b, o, j, d, w))), f(b, o, out(b, o, j, 1n, way.first(b, o, j, d, w))))

# The words of Native
# -------------------

def whole.is(+n: Re.Nums, w: Nt.Wd, +lo: U32, +hi: U32, h: Re.Whole(n, w, lo, hi)) -> Re.Is(n, w, lo, hi):
  match w h:
    case Nt.Wd.ptr{_, _, _, _} h0:
      h0
    case Nt.Wd.ctor{_} h0:
      h0
    case Nt.Wd.odd{_} h0:
      h0
    case Nt.Wd.lab{_} h0:
      h0
    case Nt.Wd.rfl{} h0:
      h0
    case Nt.Wd.opq{} h0:
      h0
    case Nt.Wd.nil{} h0:
      h0
    case Nt.Wd.nat{_} h0:
      h0
    case Nt.Wd.word{_, _} h0:
      h0
    case Nt.Wd.u32{_} h0:
      h0
    case Nt.Wd.fun{_} h0:
      h0
    case Nt.Wd.exp{_} h0:
      h0
    case Nt.Wd.none{} h0:
      h0
    case Nt.Wd.hdr{_, _} h0:
      h0
    case Nt.Wd.fwd{_} h0:
      h0
    case Nt.Wd.adr{_} h0:
      h0
    case Nt.Wd.num{_} h0:
      h0
    case Nt.Wd.arr{_, _, _, _} h0:
      h0
    case Nt.Wd.slot{_, _} h0:
      h0
    case Nt.Wd.raw{+bs} Tuple{Tuple{_, no}, _}:
      Empty.absurd(Re.Is(n, Nt.Wd.raw{bs}, lo, hi), no)
    case Nt.Wd.flat{_, _} _:
      Unit{}

def asks.move(c: Nat, +ws: Ws(), +j: Nat, +v: Nt.Wd, +i: Nat, +lt: Li.Le(1n+j, i), h: Ss.Asks(c, ws, i)) -> Ss.Asks(c, Nt.Wds.set(ws, j, v), i):
  match c h:
    case 0n _:
      Unit{}
    case 1n+p Tuple{Tuple{+b, e}, rest}:
      ((b, (%Equal.sym(Nt.Wd, Nt.Mem.get(Nt.Wds.set(ws, j, v), i), Nt.Mem.get(ws, i), M.get.other(ws, j, i, v, K.lt.ne(j, i, K.le.lt(j, i, lt)))) : {Nt.Test.run(Nt.Test.ptr{}, _, Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>}; e)),
        asks.move(p, ws, j, v, 1n+i, K.le.succ(1n+j, i, lt), rest))
