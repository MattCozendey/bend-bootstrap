# arrays: Rt.array.fine and Rt.array.shape
# ========================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Select/impl.bend as Sl
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ../../../Shared/proofs/lin.bend as L
import ./gc_mem.bend as M
import ./gc_does.bend as D
import ./gc_ops.bend as O
import ./gc_fits.bend as Ft
import ./arr_spec.bend as A
import ./arr_els.bend as Ae
import ./arr_ops.bend as Ao
import ./arr_row.bend as Aw

# Words
# -----

# the machine can ask whether w is an element
def Value(+w: Nt.Wd) -> Data:
  {Nt.Wd.sort(w) == Nt.Sort.value{} : Nt.Sort}

def Values(w: List<&2, Nt.Wd>) -> Data:
  match w:
    case Nil{}:
      Unit
    case Con{+v, rest}:
      Sp.And(Value(v), Values(rest))

def Sort.is_value(s: Nt.Sort) -> Bool:
  match s:
    case Nt.Sort.value{}:
      True{}
    case _:
      False{}

def no.value(-A: Data, +s: Nt.Sort, e: {Sort.is_value(s) == False{} : Bool}, h: {s == Nt.Sort.value{} : Nt.Sort}) -> A:
  K.ft(A, Equal.trans(Bool, True{}, Sort.is_value(s), False{}, Equal.sym(Bool, Sort.is_value(s), True{}, Equal.cong(Nt.Sort, Bool, x => Sort.is_value(x), s, Nt.Sort.value{}, h)), e))

# a flat array is no scalar
def and.false(b: Bool) -> {(b && False{}) == False{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def arr.no(-A: Data, +b: Bool, h: {(b && False{}) == True{} : Bool}) -> A:
  K.ft(A, Equal.trans(Bool, True{}, b && False{}, False{}, Equal.sym(Bool, b && False{}, True{}, h), and.false(b)))

def Scalar.test(+x: Nt.Wd) -> Maybe<&2, Bool>:
  Nt.State.test(Nt.State{Nil{}, Nil{}, 0n, 0n, Nil{}}, Nt.Test.nil{}, Sl.Exp.scalar(Rt.L(0n), Rt.W(Nt.Wd.rfl{})), Sl.Exp.any(), [x])

def scalar.test(x: Nt.Wd, h: Value(x)) -> {Scalar.test(x) == Some{Bool.not(A.Wd.is_scalar(x))} : Maybe<&2, Bool>}:
  match x:
    case Nt.Wd.ctor{+k}:
      {==}
    case Nt.Wd.lab{+k}:
      {==}
    case Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.nat{+n}:
      {==}
    case Nt.Wd.word{+n, +w}:
      {==}
    case Nt.Wd.u32{+w}:
      {==}
    case Nt.Wd.arr{+a, +s, +k, +uw1717}:
      %Equal.sym(Bool, Nt.Nat.fits8(a) && False{}, False{}, and.false(Nt.Nat.fits8(a))) : {Some{True{}} == Some{Bool.not(_)} : Maybe<&2, Bool>}
      {==}
    case Nt.Wd.ptr{+t, True{}, +a, +uw1718}:
      {==}
    case Nt.Wd.ptr{+t, False{}, +a, +uw1719}:
      {==}
    case Nt.Wd.odd{+k}:
      {==}
    case Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.fun{+f}:
      {==}
    case Nt.Wd.exp{+f}:
      {==}
    case Nt.Wd.none{}:
      no.value({Scalar.test(Nt.Wd.none{}) == Some{Bool.not(A.Wd.is_scalar(Nt.Wd.none{}))} : Maybe<&2, Bool>}, Nt.Wd.sort(Nt.Wd.none{}), {==}, h)
    case Nt.Wd.hdr{+n, +f}:
      no.value({Scalar.test(Nt.Wd.hdr{n, f}) == Some{Bool.not(A.Wd.is_scalar(Nt.Wd.hdr{n, f}))} : Maybe<&2, Bool>}, Nt.Wd.sort(Nt.Wd.hdr{n, f}), {==}, h)
    case Nt.Wd.fwd{+a}:
      no.value({Scalar.test(Nt.Wd.fwd{a}) == Some{Bool.not(A.Wd.is_scalar(Nt.Wd.fwd{a}))} : Maybe<&2, Bool>}, Nt.Wd.sort(Nt.Wd.fwd{a}), {==}, h)
    case Nt.Wd.adr{+a}:
      no.value({Scalar.test(Nt.Wd.adr{a}) == Some{Bool.not(A.Wd.is_scalar(Nt.Wd.adr{a}))} : Maybe<&2, Bool>}, Nt.Wd.sort(Nt.Wd.adr{a}), {==}, h)
    case Nt.Wd.num{+n}:
      no.value({Scalar.test(Nt.Wd.num{n}) == Some{Bool.not(A.Wd.is_scalar(Nt.Wd.num{n}))} : Maybe<&2, Bool>}, Nt.Wd.sort(Nt.Wd.num{n}), {==}, h)
    case Nt.Wd.flat{+ws, +p}:
      no.value({Scalar.test(Nt.Wd.flat{ws, p}) == Some{Bool.not(A.Wd.is_scalar(Nt.Wd.flat{ws, p}))} : Maybe<&2, Bool>}, Nt.Wd.sort(Nt.Wd.flat{ws, p}), {==}, h)
    case Nt.Wd.slot{+a, +n}:
      no.value({Scalar.test(Nt.Wd.slot{a, n}) == Some{Bool.not(A.Wd.is_scalar(Nt.Wd.slot{a, n}))} : Maybe<&2, Bool>}, Nt.Wd.sort(Nt.Wd.slot{a, n}), {==}, h)
    case Nt.Wd.raw{+bs}:
      no.value({Scalar.test(Nt.Wd.raw{bs}) == Some{Bool.not(A.Wd.is_scalar(Nt.Wd.raw{bs}))} : Maybe<&2, Bool>}, Nt.Wd.sort(Nt.Wd.raw{bs}), {==}, h)

def Ptr.no(+w: Nt.Wd) -> Data:
  {Nt.Test.run(Nt.Test.ptr{}, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}

def scalar.ptr(w: Nt.Wd, h: {A.Wd.is_scalar(w) == True{} : Bool}) -> Ptr.no(w):
  match w:
    case Nt.Wd.ctor{+k}:
      {==}
    case Nt.Wd.lab{+k}:
      {==}
    case Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.nat{+n}:
      {==}
    case Nt.Wd.word{+n, +w}:
      {==}
    case Nt.Wd.u32{+w}:
      {==}
    case Nt.Wd.arr{+a, +s, +k, +uw1720}:
      arr.no(Ptr.no(Nt.Wd.arr{a, s, k, uw1720}), Nt.Nat.fits8(a), h)
    case Nt.Wd.ptr{+t, True{}, +a, +uw1721}:
      K.ft(Ptr.no(Nt.Wd.ptr{t, True{}, a, uw1721}), Equal.sym(Bool, False{}, True{}, h))
    case Nt.Wd.ptr{+t, False{}, +a, +uw1722}:
      K.ft(Ptr.no(Nt.Wd.ptr{t, False{}, a, uw1722}), Equal.sym(Bool, False{}, True{}, h))
    case Nt.Wd.odd{+k}:
      K.ft(Ptr.no(Nt.Wd.odd{k}), Equal.sym(Bool, False{}, True{}, h))
    case Nt.Wd.opq{}:
      K.ft(Ptr.no(Nt.Wd.opq{}), Equal.sym(Bool, False{}, True{}, h))
    case Nt.Wd.nil{}:
      K.ft(Ptr.no(Nt.Wd.nil{}), Equal.sym(Bool, False{}, True{}, h))
    case Nt.Wd.fun{+f}:
      K.ft(Ptr.no(Nt.Wd.fun{f}), Equal.sym(Bool, False{}, True{}, h))
    case Nt.Wd.exp{+f}:
      K.ft(Ptr.no(Nt.Wd.exp{f}), Equal.sym(Bool, False{}, True{}, h))
    case Nt.Wd.none{}:
      K.ft(Ptr.no(Nt.Wd.none{}), Equal.sym(Bool, False{}, True{}, h))
    case Nt.Wd.hdr{+n, +f}:
      K.ft(Ptr.no(Nt.Wd.hdr{n, f}), Equal.sym(Bool, False{}, True{}, h))
    case Nt.Wd.fwd{+a}:
      K.ft(Ptr.no(Nt.Wd.fwd{a}), Equal.sym(Bool, False{}, True{}, h))
    case Nt.Wd.adr{+a}:
      K.ft(Ptr.no(Nt.Wd.adr{a}), Equal.sym(Bool, False{}, True{}, h))
    case Nt.Wd.num{+n}:
      K.ft(Ptr.no(Nt.Wd.num{n}), Equal.sym(Bool, False{}, True{}, h))
    case Nt.Wd.flat{+ws, +p}:
      K.ft(Ptr.no(Nt.Wd.flat{ws, p}), Equal.sym(Bool, False{}, True{}, h))
    case Nt.Wd.slot{+a, +n}:
      K.ft(Ptr.no(Nt.Wd.slot{a, n}), Equal.sym(Bool, False{}, True{}, h))
    case Nt.Wd.raw{+bs}:
      K.ft(Ptr.no(Nt.Wd.raw{bs}), Equal.sym(Bool, False{}, True{}, h))

# a scalar has no bit u
def scalar.u(w: Nt.Wd, h: {A.Wd.is_scalar(w) == True{} : Bool}) -> {Nt.Wd.u(w) == False{} : Bool}:
  match w:
    case Nt.Wd.ctor{+k}:
      {==}
    case Nt.Wd.lab{+k}:
      {==}
    case Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.nat{+n}:
      {==}
    case Nt.Wd.word{+n, +w}:
      {==}
    case Nt.Wd.u32{+w}:
      {==}
    case Nt.Wd.arr{+a, +s, +k, +uw1720}:
      arr.no({Nt.Wd.u(Nt.Wd.arr{a, s, k, uw1720}) == False{} : Bool}, Nt.Nat.fits8(a), h)
    case Nt.Wd.ptr{+t, True{}, +a, +uw1721}:
      K.ft({Nt.Wd.u(Nt.Wd.ptr{t, True{}, a, uw1721}) == False{} : Bool}, Equal.sym(Bool, False{}, True{}, h))
    case Nt.Wd.ptr{+t, False{}, +a, +uw1722}:
      K.ft({Nt.Wd.u(Nt.Wd.ptr{t, False{}, a, uw1722}) == False{} : Bool}, Equal.sym(Bool, False{}, True{}, h))
    case Nt.Wd.odd{+k}:
      {==}
    case Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.fun{+f}:
      {==}
    case Nt.Wd.exp{+f}:
      {==}
    case Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{+n, +f}:
      {==}
    case Nt.Wd.fwd{+a}:
      {==}
    case Nt.Wd.adr{+a}:
      {==}
    case Nt.Wd.num{+n}:
      {==}
    case Nt.Wd.flat{+ws, +p}:
      {==}
    case Nt.Wd.slot{+a, +n}:
      {==}
    case Nt.Wd.raw{+bs}:
      {==}

# What is known of a value
# ------------------------

# the cell of the kind t at a
def Inside(+s: Nt.State, t: Nt.Cell, +a: Nat) -> Data:
  match t:
    case Nt.Cell.ctor{_, +r}:
      Hp.Ex(List<&2, Nt.Wd>, w => Sp.And(Sp.And(Sp.Le(1n, r), {Nt.Nat.fits(r) == True{} : Bool}), Sp.And({List.length(&2, Nt.Wd, w) == r : Nat}, Sp.And(Sp.And(Sp.Le(2n, a), {Nt.Nat.fits(a) == True{} : Bool}), Sp.And(Aw.Cells(s, w, a), Values(w))))))
    case _:
      Unit

# a value that is Data, and no flat array: a scalar, or a pointer to a cell
def Known(+s: Nt.State, +v: Nt.Wd) -> Data:
  Sp.Alt({A.Wd.is_scalar(v) == True{} : Bool}, Hp.Ex(Nt.Cell, t => Hp.Ex(Nat, a => Hp.Ex(Bool, o => Sp.And({v == Nt.Wd.ptr{t, True{}, a, o} : Nt.Wd}, Inside(s, t, a))))))

# the value v is an element of the shape t with the fields w
def Elem(+s: Nt.State, +v: Nt.Wd, +t: A.Sh, +w: List<&2, Nt.Wd>) -> Data:
  Sp.Alt(Sp.And({t == A.Sh.one() : A.Sh}, {w == [v] : List<&2, Nt.Wd>}), Hp.Ex(List<&2, Word(8n)>, k => Hp.Ex(Nat, r => Hp.Ex(Nat, a => Hp.Ex(Bool, o => Sp.And({t == A.Sh{k, r, True{}} : A.Sh}, Sp.And({v == Nt.Wd.ptr{Nt.Cell.ctor{k, r}, True{}, a, o} : Nt.Wd}, Aw.Cells(s, w, a))))))))

# all that a store needs of it
def Element(+s: Nt.State, +v: Nt.Wd, +t: A.Sh, +w: List<&2, Nt.Wd>) -> Data:
  Sp.And(Elem(s, v, t, w), Sp.And(Aw.Val(s, v, w), Sp.And(A.Sh.fine(t), A.Row.is(A.Sh.r(t), w))))

# Rt.array.fine
# -------------

def Fine.run(+k: Nat, +v: Nt.Wd, +i: Nat, +r: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.array.fine()}, [v, Nt.Wd.num{i}, Nt.Wd.num{r}], s, fs)

def Fine.found(+fs: List<&2, Nt.Fun>) -> Data:
  {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.fine()}) == Some{Rt.Fun.array.fine()} : Maybe<&2, Nt.Fun>}

def Fined(+w: List<&2, Nt.Wd>, +s: Nt.State, +u: Nt.Res) -> Data:
  Sp.Alt(Sp.And({u == Nt.Res.ret{Nt.Wd.num{0n}, s} : Nt.Res}, A.Row.fine(w)), {u == Nt.Res.ret{Nt.Wd.none{}, s} : Nt.Res})

def fine.end(s: Nt.State, +q: Nat, +v: Nt.Wd, +r: Nat, +fs: List<&2, Nt.Fun>, +found: Fine.found(fs)) -> {Fine.run(1n+q, v, r, r, s, fs) == Nt.Res.ret{Nt.Wd.num{0n}, s} : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      D.fun.run(Rt.Fun.array.fine(), q, [v, Nt.Wd.num{r}, Nt.Wd.num{r}], Nt.State{m, gs, pages, max, oks}, fs, Nt.Res.ret{Nt.Wd.num{0n}, Nt.State{m, gs, pages, max, oks}}, found, {==},
        Inl{(O.some(Bool, Nat.is_eq(r, r), True{}, K.eq.refl(r)), (Nt.Wd.num{0n}, ({==}, {==})))})

# the word i of a cell
def Load(+s: Nt.State, +t: Nt.Cell, +a: Nat, +ou: Bool, +i: Nat, +r: Nat, +x: Nt.Wd) -> Data:
  {Nt.State.exp(s, Nt.Exp.load{Rt.Plus(Rt.Op1(Nt.Op.adr{}, Rt.L(0n)), Rt.L(1n)), 0n}, [Nt.Wd.ptr{t, True{}, a, ou}, Nt.Wd.num{i}, Nt.Wd.num{r}]) == Some{x} : Maybe<&2, Nt.Wd>}

def load(s: Nt.State, +t: Nt.Cell, +a: Nat, +ou: Bool, +i: Nat, +r: Nat, +x: Nt.Wd, +fa: {Nt.Nat.fits(a) == True{} : Bool}, +fi: {Nt.Nat.fits(Nat.add(i, a)) == True{} : Bool}, h: {Aw.State.at(s, Nat.add(i, a)) == Some{x} : Maybe<&2, Nt.Wd>}) -> Load(s, t, a, ou, i, r, x):
  match s:
    case Nt.State{+m, _, +pages, _, _}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Exp.op.run(Nt.Op.plus{}, Nt.Op.run(Nt.Op.adr{}, Nt.Wd.ptr{t, True{}, a, ou}, Nt.Wd.none{}), Some{Nt.Wd.num{i}}), Some{Nt.Wd.adr{Nat.add(i, a)}},
        Ao.op.at(Nt.Op.plus{}, Nt.Op.run(Nt.Op.adr{}, Nt.Wd.ptr{t, True{}, a, ou}, Nt.Wd.none{}), Some{Nt.Wd.num{i}}, Nt.Wd.adr{a}, Nt.Wd.num{i}, Some{Nt.Wd.adr{Nat.add(i, a)}}, O.fit.yes(Nt.Wd.adr{a}, Nt.Nat.fits(a), fa), {==}, Ao.plus(a, i, Nat.add(i, a), {==}, fi))) :
        {Nt.Exp.load.run(m, pages, _, 0n) == Some{x} : Maybe<&2, Nt.Wd>}
      h

def not.yes(-b: Bool, +x: Nt.Wd, e: {A.Wd.is_scalar(x) == b : Bool}, h: Value(x)) -> {Scalar.test(x) == Some{Bool.not(b)} : Maybe<&2, Bool>}:
  %e : {Scalar.test(x) == Some{Bool.not(_)} : Maybe<&2, Bool>}
  scalar.test(x, h)

def fine.no(s: Nt.State, +q: Nat, +t: Nt.Cell, +a: Nat, +ou: Bool, +i: Nat, +r: Nat, +x: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Fine.found(fs), +ne: {Nat.is_eq(i, r) == False{} : Bool}, +l: Load(s, t, a, ou, i, r, x), +h: {Scalar.test(x) == Some{True{}} : Maybe<&2, Bool>}) ->
  {Fine.run(1n+q, Nt.Wd.ptr{t, True{}, a, ou}, i, r, s, fs) == Nt.Res.ret{Nt.Wd.none{}, s} : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      D.fun.run(Rt.Fun.array.fine(), q, [Nt.Wd.ptr{t, True{}, a, ou}, Nt.Wd.num{i}, Nt.Wd.num{r}], Nt.State{m, gs, pages, max, oks}, fs, Nt.Res.ret{Nt.Wd.none{}, Nt.State{m, gs, pages, max, oks}}, found, {==},
        Inr{(O.some(Bool, Nat.is_eq(i, r), False{}, ne), (x, (l, Inl{(h, (Nt.Wd.none{}, ({==}, {==})))})))})

def fine.yes(s: Nt.State, +q: Nat, +t: Nt.Cell, +a: Nat, +ou: Bool, +i: Nat, +r: Nat, +x: Nt.Wd, +fs: List<&2, Nt.Fun>, +u: Nt.Res, +found: Fine.found(fs), +ne: {Nat.is_eq(i, r) == False{} : Bool}, +fi: {Nt.Nat.fits(1n+i) == True{} : Bool}, +l: Load(s, t, a, ou, i, r, x),
  +h: {Scalar.test(x) == Some{False{}} : Maybe<&2, Bool>}, g: {Fine.run(q, Nt.Wd.ptr{t, True{}, a, ou}, 1n+i, r, s, fs) == u : Nt.Res}) -> {Fine.run(1n+q, Nt.Wd.ptr{t, True{}, a, ou}, i, r, s, fs) == u : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      +v = {Nt.Wd.ptr{t, True{}, a, ou} : Nt.Wd}
      D.fun.run(Rt.Fun.array.fine(), q, [v, Nt.Wd.num{i}, Nt.Wd.num{r}], Nt.State{m, gs, pages, max, oks}, fs, u, found, {==},
        Inr{(O.some(Bool, Nat.is_eq(i, r), False{}, ne), (x, (l, Inr{(h, ([v, Nt.Wd.num{1n+i}, Nt.Wd.num{r}], (Ao.cons(Some{v}, v, Nt.Wds.cons(Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{i}, Nt.Wd.num{1n}), Some{[Nt.Wd.num{r}]}), [Nt.Wd.num{1n+i}, Nt.Wd.num{r}], {==},
            Ao.cons(Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{i}, Nt.Wd.num{1n}), Nt.Wd.num{1n+i}, Some{[Nt.Wd.num{r}]}, [Nt.Wd.num{r}], Ao.add(i, 1n, 1n+i, {==}, fi), {==})), g)))})))})

def fine.next(+q: Nat, +t: Nt.Cell, +a: Nat, +ou: Bool, +i: Nat, +r: Nat, +x: Nt.Wd, +rest: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: Fine.found(fs), +ne: {Nat.is_eq(i, r) == False{} : Bool}, +fi: {Nt.Nat.fits(1n+i) == True{} : Bool}, +l: Load(s, t, a, ou, i, r, x), +val: Value(x),
  h: Fined(rest, s, Fine.run(q, Nt.Wd.ptr{t, True{}, a, ou}, 1n+i, r, s, fs)), k: Ae.Known(A.Wd.is_scalar(x))) -> Fined(Con{x, rest}, s, Fine.run(1n+q, Nt.Wd.ptr{t, True{}, a, ou}, i, r, s, fs)):
  match h k:
    case _ Inr{e}:
      Inr{fine.no(s, q, t, a, ou, i, r, x, fs, found, ne, l, not.yes(False{}, x, e, val))}
    case Inl{Tuple{g, f}} Inl{+e}:
      Inl{(fine.yes(s, q, t, a, ou, i, r, x, fs, Nt.Res.ret{Nt.Wd.num{0n}, s}, found, ne, fi, l, not.yes(True{}, x, e, val), g), (e, f))}
    case Inr{g} Inl{+e}:
      Inr{fine.yes(s, q, t, a, ou, i, r, x, fs, Nt.Res.ret{Nt.Wd.none{}, s}, found, ne, fi, l, not.yes(True{}, x, e, val), g)}

# LAW: the loop tests the words w of a cell, from i on
def fine.run(k: Nat, w: List<&2, Nt.Wd>, +t: Nt.Cell, +a: Nat, +ou: Bool, +i: Nat, +r: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: Fine.found(fs), +fa: {Nt.Nat.fits(a) == True{} : Bool}, +sum: {Nat.add(List.length(&2, Nt.Wd, w), i) == r : Nat}, +most: Sp.Le(r, Sl.Row.most()),
  +cells: Aw.Cells(s, w, Nat.add(i, a)), +vals: Values(w), +steps: Sp.Le(1n+List.length(&2, Nt.Wd, w), k)) -> Fined(w, s, Fine.run(k, Nt.Wd.ptr{t, True{}, a, ou}, i, r, s, fs)):
  match k w cells vals:
    case 0n +w0 _ _:
      K.ff(Fined(w0, s, Fine.run(0n, Nt.Wd.ptr{t, True{}, a, ou}, i, r, s, fs)), steps)
    case 1n+(+q) Nil{} _ _:
      %sum : Fined(Nil{}, s, Fine.run(1n+q, Nt.Wd.ptr{t, True{}, a, ou}, i, _, s, fs))
      Inl{(fine.end(s, q, Nt.Wd.ptr{t, True{}, a, ou}, i, fs, found), Unit{})}
    case 1n+(+q) Con{+x, +rest} Tuple{Tuple{+fi, +has}, +more} Tuple{+val, vs}:
      +n = List.length(&2, Nt.Wd, rest)
      +le = {L.eq.le(1n+Nat.add(n, i), r, sum) : Sp.Le(1n+Nat.add(n, i), r)}
      +ir = {L.le([i, r, n], [L.F{L.P{L.C{1n}, L.P{L.V{2n}, L.V{0n}}}, L.V{1n}}], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, (le, {==})) : Sp.Le(1n+i, r)}
      fine.next(q, t, a, ou, i, r, x, rest, s, fs, found, M.ne.lt(i, r, ir), Ft.fits.le(1n+i, 8, K.le.trans(1n+i, r, 8n, ir, most)), load(s, t, a, ou, i, r, x, fa, fi, has), val,
        fine.run(q, rest, t, a, ou, 1n+i, r, s, fs, found, fa, Equal.trans(Nat, Nat.add(n, 1n+i), 1n+Nat.add(n, i), r, K.add.succ(n, i), sum), most, more, vs, steps), Ae.known(A.Wd.is_scalar(x)))

# Rt.array.shape
# --------------

def Shape.run(+k: Nat, +v: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.array.shape()}, [v], s, fs)

def Shape.found(+fs: List<&2, Nt.Fun>) -> Data:
  Sp.And({Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.shape()}) == Some{Rt.Fun.array.shape()} : Maybe<&2, Nt.Fun>}, Fine.found(fs))

# the run u gives the shape of v, or none
def Shaped(+s: Nt.State, +v: Nt.Wd, +u: Nt.Res) -> Data:
  Sp.Alt({u == Nt.Res.ret{Nt.Wd.none{}, s} : Nt.Res}, Hp.Ex(A.Sh, t => Hp.Ex(Nat, b => Hp.Ex(List<&2, Nt.Wd>, w => Sp.And({u == Nt.Res.ret{A.Sh.word(t, b, Nt.Wd.u(v)), s} : Nt.Res}, Element(s, v, t, w))))))

def shape.one(s: Nt.State, +q: Nat, +v: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.shape()}) == Some{Rt.Fun.array.shape()} : Maybe<&2, Nt.Fun>}, +np: Ptr.no(v)) -> {Shape.run(1n+q, v, s, fs) == Nt.Res.ret{Rt.Shape.one(), s} : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      D.fun.run(Rt.Fun.array.shape(), q, [v], Nt.State{m, gs, pages, max, oks}, fs, Nt.Res.ret{Rt.Shape.one(), Nt.State{m, gs, pages, max, oks}}, found, {==}, Inr{(np, (Rt.Shape.one(), ({==}, {==})))})

# a cell of another kind
def shape.no(s: Nt.State, +q: Nat, +t: Nt.Cell, +a: Nat, +ou: Bool, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.shape()}) == Some{Rt.Fun.array.shape()} : Maybe<&2, Nt.Fun>}, +nc: {Nt.Test.run(Nt.Test.is_ctor{}, Nt.Wd.ptr{t, True{}, a, ou}, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}) ->
  {Shape.run(1n+q, Nt.Wd.ptr{t, True{}, a, ou}, s, fs) == Nt.Res.ret{Nt.Wd.none{}, s} : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      D.fun.run(Rt.Fun.array.shape(), q, [Nt.Wd.ptr{t, True{}, a, ou}], Nt.State{m, gs, pages, max, oks}, fs, Nt.Res.ret{Nt.Wd.none{}, Nt.State{m, gs, pages, max, oks}}, found, {==}, Inl{({==}, Inr{(nc, (Nt.Wd.none{}, ({==}, {==})))})})

def Width(+k: List<&2, Word(8n)>, +r: Nat, +a: Nat, +ou: Bool) -> Maybe<&2, Nt.Wd>:
  Nt.Op.run(Nt.Op.size{}, Nt.Wd.none{}, Nt.Wd.ptr{Nt.Cell.ctor{k, r}, True{}, a, ou})

# the code after the test for a constructor
def Shape.rest() -> Nt.Ins:
  Rt.Lt(Rt.N(Sl.Row.most()), Rt.Shape.width(Rt.L(0n)), Rt.Ret(Nt.Wd.none{}),
    Nt.Ins.call{Rt.Rt.array.fine(), [Rt.L(0n), Rt.N(0n), Rt.Shape.width(Rt.L(0n))], Rt.If1(Nt.Test.none{}, Rt.L(1n), Rt.Ret(Nt.Wd.none{}), Nt.Ins.ret{Rt.L(0n)})})

def shape.ctor(s: Nt.State, +q: Nat, +k: List<&2, Word(8n)>, +r: Nat, +a: Nat, +ou: Bool, +fs: List<&2, Nt.Fun>, +u: Nt.Res, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.shape()}) == Some{Rt.Fun.array.shape()} : Maybe<&2, Nt.Fun>}, h: D.Does(Shape.rest(), q, [Nt.Wd.ptr{Nt.Cell.ctor{k, r}, True{}, a, ou}], s, fs, u)) ->
  {Shape.run(1n+q, Nt.Wd.ptr{Nt.Cell.ctor{k, r}, True{}, a, ou}, s, fs) == u : Nt.Res}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      D.fun.run(Rt.Fun.array.shape(), q, [Nt.Wd.ptr{Nt.Cell.ctor{k, r}, True{}, a, ou}], Nt.State{m, gs, pages, max, oks}, fs, u, found, {==}, Inl{({==}, Inl{({==}, h)})})

# more fields than an element can have
def rest.more(s: Nt.State, +q: Nat, +k: List<&2, Word(8n)>, +r: Nat, +a: Nat, +ou: Bool, +fs: List<&2, Nt.Fun>, +fr: {Nt.Nat.fits(r) == True{} : Bool}, +gt: Sp.Le(9n, r)) -> D.Does(Shape.rest(), q, [Nt.Wd.ptr{Nt.Cell.ctor{k, r}, True{}, a, ou}], s, fs, Nt.Res.ret{Nt.Wd.none{}, s}):
  match s:
    case Nt.State{_, _, _, _, _}:
      Inl{(Ao.test.at(Nt.Test.lt{}, Some{Nt.Wd.num{Sl.Row.most()}}, Width(k, r, a, ou), Nt.Wd.num{Sl.Row.most()}, Nt.Wd.num{r}, Some{True{}}, {==}, O.fit.yes(Nt.Wd.num{r}, Nt.Nat.fits(r), fr), O.some(Bool, Nat.is_lt(8n, r), True{}, K.le.lt(8n, r, gt))), (Nt.Wd.none{}, ({==}, {==})))}

def rest.few(s: Nt.State, +q: Nat, +k: List<&2, Word(8n)>, +r: Nat, +a: Nat, +ou: Bool, +fs: List<&2, Nt.Fun>, +u: Nt.Res, +x: Nt.Wd, +fr: {Nt.Nat.fits(r) == True{} : Bool}, +le: Sp.Le(r, 8n), +run: {Fine.run(q, Nt.Wd.ptr{Nt.Cell.ctor{k, r}, True{}, a, ou}, 0n, r, s, fs) == Nt.Res.ret{x, s} : Nt.Res},
  h: D.Does(Rt.If1(Nt.Test.none{}, Rt.L(1n), Rt.Ret(Nt.Wd.none{}), Nt.Ins.ret{Rt.L(0n)}), q, [Nt.Wd.ptr{Nt.Cell.ctor{k, r}, True{}, a, ou}, x], s, fs, u)) -> D.Does(Shape.rest(), q, [Nt.Wd.ptr{Nt.Cell.ctor{k, r}, True{}, a, ou}], s, fs, u):
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      +v = {Nt.Wd.ptr{Nt.Cell.ctor{k, r}, True{}, a, ou} : Nt.Wd}
      +w = {O.fit.yes(Nt.Wd.num{r}, Nt.Nat.fits(r), fr) : {Width(k, r, a, ou) == Some{Nt.Wd.num{r}} : Maybe<&2, Nt.Wd>}}
      Inr{(Ao.test.at(Nt.Test.lt{}, Some{Nt.Wd.num{Sl.Row.most()}}, Width(k, r, a, ou), Nt.Wd.num{Sl.Row.most()}, Nt.Wd.num{r}, Some{False{}}, {==}, w, O.some(Bool, Nat.is_lt(8n, r), False{}, O.not.lt(8n, r, le))),
        ([v, Nt.Wd.num{0n}, Nt.Wd.num{r}], (x, (Nt.State{m, gs, pages, max, oks}, (Ao.cons(Some{v}, v, Nt.Wds.cons(Some{Nt.Wd.num{0n}}, Nt.Wds.cons(Width(k, r, a, ou), Some{Nil{}})), [Nt.Wd.num{0n}, Nt.Wd.num{r}], {==},
            Ao.cons(Some{Nt.Wd.num{0n}}, Nt.Wd.num{0n}, Nt.Wds.cons(Width(k, r, a, ou), Some{Nil{}}), [Nt.Wd.num{r}], {==}, Ao.cons(Width(k, r, a, ou), Nt.Wd.num{r}, Some{Nil{}}, Nil{}, w, {==}))), (run, h))))))}

def last.none(s: Nt.State, +q: Nat, +v: Nt.Wd, +fs: List<&2, Nt.Fun>) -> D.Does(Rt.If1(Nt.Test.none{}, Rt.L(1n), Rt.Ret(Nt.Wd.none{}), Nt.Ins.ret{Rt.L(0n)}), q, [v, Nt.Wd.none{}], s, fs, Nt.Res.ret{Nt.Wd.none{}, s}):
  match s:
    case Nt.State{_, _, _, _, _}:
      Inl{({==}, (Nt.Wd.none{}, ({==}, {==})))}

def last.some(s: Nt.State, +q: Nat, +v: Nt.Wd, +fs: List<&2, Nt.Fun>) -> D.Does(Rt.If1(Nt.Test.none{}, Rt.L(1n), Rt.Ret(Nt.Wd.none{}), Nt.Ins.ret{Rt.L(0n)}), q, [v, Nt.Wd.num{0n}], s, fs, Nt.Res.ret{v, s}):
  match s:
    case Nt.State{_, _, _, _, _}:
      Inr{({==}, (v, ({==}, {==})))}

# the word of a row's shape, with the bit u o
def word.ptr(+k: List<&2, Word(8n)>, +r: Nat, +a: Nat, +o: Bool) -> {Nt.Wd.ptr{Nt.Cell.ctor{k, r}, True{}, a, o} == A.Sh.word(A.Sh{k, r, True{}}, a, o) : Nt.Wd}:
  match o:
    case True{}:
      {==}
    case False{}:
      {==}

def shape.fine(+q: Nat, +k: List<&2, Word(8n)>, +r: Nat, +a: Nat, +ou: Bool, +w: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.shape()}) == Some{Rt.Fun.array.shape()} : Maybe<&2, Nt.Fun>}, +fr: {Nt.Nat.fits(r) == True{} : Bool}, +one: Sp.Le(1n, r), +le: Sp.Le(r, 8n),
  +len: {List.length(&2, Nt.Wd, w) == r : Nat}, +lo: Sp.And(Sp.Le(2n, a), {Nt.Nat.fits(a) == True{} : Bool}), +cells: Aw.Cells(s, w, a), h: Fined(w, s, Fine.run(q, Nt.Wd.ptr{Nt.Cell.ctor{k, r}, True{}, a, ou}, 0n, r, s, fs))) -> Shaped(s, Nt.Wd.ptr{Nt.Cell.ctor{k, r}, True{}, a, ou}, Shape.run(1n+q, Nt.Wd.ptr{Nt.Cell.ctor{k, r}, True{}, a, ou}, s, fs)):
  match h:
    case Inr{+g}:
      Inl{shape.ctor(s, q, k, r, a, ou, fs, Nt.Res.ret{Nt.Wd.none{}, s}, found, rest.few(s, q, k, r, a, ou, fs, Nt.Res.ret{Nt.Wd.none{}, s}, Nt.Wd.none{}, fr, le, g, last.none(s, q, Nt.Wd.ptr{Nt.Cell.ctor{k, r}, True{}, a, ou}, fs)))}
    case Inl{Tuple{+g, f}}:
      +v = {Nt.Wd.ptr{Nt.Cell.ctor{k, r}, True{}, a, ou} : Nt.Wd}
      Inr{(A.Sh{k, r, True{}}, (a, (w, ((%word.ptr(k, r, a, ou) : {Shape.run(1n+q, v, s, fs) == Nt.Res.ret{_, s} : Nt.Res}; shape.ctor(s, q, k, r, a, ou, fs, Nt.Res.ret{v, s}, found, rest.few(s, q, k, r, a, ou, fs, Nt.Res.ret{v, s}, Nt.Wd.num{0n}, fr, le, g, last.some(s, q, v, fs)))),
        (Inr{(k, (r, (a, (ou, ({==}, ({==}, cells))))))}, (Inr{(Nt.Cell.ctor{k, r}, (True{}, (a, (ou, ({==}, (lo, cells))))))}, (Inr{({==}, (one, le))}, (len, f))))))))}

def shape.few(+q: Nat, +k: List<&2, Word(8n)>, +r: Nat, +a: Nat, +ou: Bool, +w: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, found: Shape.found(fs), +fr: {Nt.Nat.fits(r) == True{} : Bool}, +one: Sp.Le(1n, r), +len: {List.length(&2, Nt.Wd, w) == r : Nat}, +lo: Sp.And(Sp.Le(2n, a), {Nt.Nat.fits(a) == True{} : Bool}),
  +cells: Aw.Cells(s, w, a), vals: Values(w), +steps: Sp.Le(9n, q), h: Sp.Alt(Sp.Le(r, 8n), Sp.Le(9n, r))) -> Shaped(s, Nt.Wd.ptr{Nt.Cell.ctor{k, r}, True{}, a, ou}, Shape.run(1n+q, Nt.Wd.ptr{Nt.Cell.ctor{k, r}, True{}, a, ou}, s, fs)):
  match found h:
    case Tuple{+f1, _} Inr{+gt}:
      Inl{shape.ctor(s, q, k, r, a, ou, fs, Nt.Res.ret{Nt.Wd.none{}, s}, f1, rest.more(s, q, k, r, a, ou, fs, fr, gt))}
    case Tuple{+f1, f2} Inl{+le}:
      +n = List.length(&2, Nt.Wd, w)
      shape.fine(q, k, r, a, ou, w, s, fs, f1, fr, one, le, len, lo, cells, fine.run(q, w, Nt.Cell.ctor{k, r}, a, ou, 0n, r, s, fs, f2, K.p2.snd(Sp.Le(2n, a), {Nt.Nat.fits(a) == True{} : Bool}, lo), Equal.trans(Nat, Nat.add(n, 0n), n, r, K.add.zero(n), len), le, cells, vals,
        (%Equal.sym(Nat, n, r, len) : Sp.Le(1n+_, q); L.le([r, q], [L.F{L.V{0n}, L.C{8n}}, L.F{L.C{9n}, L.V{1n}}], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, (le, (steps, {==}))))))

def shape.cell(+q: Nat, t: Nt.Cell, +a: Nat, +ou: Bool, +s: Nt.State, +fs: List<&2, Nt.Fun>, found: Shape.found(fs), +steps: Sp.Le(9n, q), +h: Inside(s, t, a)) -> Shaped(s, Nt.Wd.ptr{t, True{}, a, ou}, Shape.run(1n+q, Nt.Wd.ptr{t, True{}, a, ou}, s, fs)):
  match t found h:
    case Nt.Cell.ctor{+k, +r} fo Tuple{+w, Tuple{Tuple{+one, +fr}, Tuple{+len, Tuple{+lo, Tuple{+cells, +vals}}}}}:
      shape.few(q, k, r, a, ou, w, s, fs, fo, fr, one, len, lo, cells, vals, steps, M.le.or(r, 8n))
    case Nt.Cell.pair{+z} Tuple{+f1, _} _:
      Inl{shape.no(s, q, Nt.Cell.pair{z}, a, ou, fs, f1, {==})}
    case Nt.Cell.con{} Tuple{+f1, _} _:
      Inl{shape.no(s, q, Nt.Cell.con{}, a, ou, fs, f1, {==})}
    case Nt.Cell.fun{} Tuple{+f1, _} _:
      Inl{shape.no(s, q, Nt.Cell.fun{}, a, ou, fs, f1, {==})}
    case Nt.Cell.exp{} Tuple{+f1, _} _:
      Inl{shape.no(s, q, Nt.Cell.exp{}, a, ou, fs, f1, {==})}
    case Nt.Cell.frame{} Tuple{+f1, _} _:
      Inl{shape.no(s, q, Nt.Cell.frame{}, a, ou, fs, f1, {==})}

# LAW: a run gives the shape of a value when it can be an element
def shape.run(k: Nat, +v: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: Shape.found(fs), +steps: Sp.Le(10n, k), +h: Known(s, v)) -> Shaped(s, v, Shape.run(k, v, s, fs)):
  match k h:
    case 0n _:
      K.ff(Shaped(s, v, Shape.run(0n, v, s, fs)), steps)
    case 1n+(+q) Inl{+sc}:
      Inr{(A.Sh.one(), (0n, ([v], ((%Equal.sym(Bool, Nt.Wd.u(v), False{}, scalar.u(v, sc)) : {Shape.run(1n+q, v, s, fs) == Nt.Res.ret{A.Sh.word(A.Sh.one(), 0n, _), s} : Nt.Res}; shape.one(s, q, v, fs, K.p2.fst({Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.array.shape()}) == Some{Rt.Fun.array.shape()} : Maybe<&2, Nt.Fun>}, Fine.found(fs), found), scalar.ptr(v, sc))), (Inl{({==}, {==})}, (Inl{(scalar.ptr(v, sc), {==})}, (Inl{{==}}, ({==}, (sc, Unit{})))))))))}
    case 1n+(+q) Inr{Tuple{+t, Tuple{+a, Tuple{+ou, Tuple{+e, +i}}}}}:
      %Equal.sym(Nt.Wd, v, Nt.Wd.ptr{t, True{}, a, ou}, e) : Shaped(s, _, Shape.run(1n+q, _, s, fs))
      shape.cell(q, t, a, ou, s, fs, found, steps, i)
