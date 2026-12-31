# roles: the first step of the writer of a block at a value with a cell
# =====================================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../names.bend as Nm
import ./block_spec.bend as S
import ./names_spec.bend as Ns
import ./block_items.bend as I
import ./block_sense.bend as Se
import ./block_leaf.bend as Lf
import ./block_state.bend as T
import ./block_one.bend as On
import ./block_run.bend as Ru
import ./block_last.bend as La
import ./block_count.bend as Co
import ./block_load.bend as Ld

# The last word of a list
# -----------------------

def Con.test(+w: Nt.Wd, +t: Bool) -> Data:
  {Nt.Exp.test.run(Nt.Test.con{}, Some{w}, Some{Nt.Wd.none{}}) == Some{t} : Maybe<&2, Bool>}

def leaf.test(+k: Nt.Wd, +m: I.Mem(), +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +w: Nt.Wd, h: Ah.Holds(Gc.Tree.leaf{k}, m, new, old, w), t: Con.test(k, False{})) -> Con.test(w, False{}):
  %Equal.sym(Nt.Wd, w, k, On.leaf.is(k, m, new, old, w, h)) : Con.test(_, False{})
  t

def ptr.test(+t: Nt.Cell, +d: Bool, +w: Nt.Wd, no: @+a: Nat -> @+u: Bool -> Con.test(Nt.Wd.ptr{t, d, a, u}, False{}), h: Hp.Ex(Nat, a => Hp.Ex(Bool, u => {w == Nt.Wd.ptr{t, d, a, u} : Nt.Wd}))) -> Con.test(w, False{}):
  (+a, (+u, +e)) = h
  %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, u}, e) : Con.test(_, False{})
  no(a, u)

def cell.test(+t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +m: I.Mem(), +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +w: Nt.Wd, no: @+a: Nat -> @+u: Bool -> Con.test(Nt.Wd.ptr{t, d, a, u}, False{}),
  h: Gc.Alt(Ah.Flat(Gc.Tree.cell{t, d, xs}, m, w), Ah.Cell(t, d, xs, m, new, old, w))) -> Con.test(w, False{}):
  match h:
    case Inl{Tuple{_, Tuple{+a, Tuple{+s, Tuple{+k, Tuple{+u, Tuple{+e, _}}}}}}}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.arr{a, s, k, u}, e) : Con.test(_, False{})
      {==}
    case Inr{+k}: ptr.test(t, d, w, no, Ah.pointer(t, d, xs, m, new, old, w, k))

def cell.no(+t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +m: I.Mem(), +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +w: Nt.Wd, no: @+a: Nat -> @+u: Bool -> Con.test(Nt.Wd.ptr{t, d, a, u}, False{}), h: Ah.Holds(Gc.Tree.cell{t, d, xs}, m, new, old, w)) -> Con.test(w, False{}):
  cell.test(t, d, xs, m, new, old, w, no, Ah.open(t, d, xs, m, new, old, w, h))

def No.list(x: Fl.Val) -> Bool:
  match x:
    case Fl.Val.con{_, _}: False{}
    case Fl.Val.nil{}: False{}
    case _: True{}

def term.no(x: Fl.Val, h: Se.Term(x)) -> {No.list(x) == True{} : Bool}:
  match x h:
    case Fl.Val.lab{_} _: {==}
    case Fl.Val.rfl{} _: {==}
    case Fl.Val.opq{} _: {==}
    case Fl.Val.tup{_, _, _} _: {==}
    case Fl.Val.ctor{_, _} _: {==}
    case Fl.Val.nat{_} _: {==}
    case Fl.Val.u32{_} _: {==}
    case Fl.Val.word{_, _} _: {==}
    case Fl.Val.odd{_} _: {==}
    case Fl.Val.fun{_, _} _: {==}
    case Fl.Val.exp{_, _} _: {==}
    case Fl.Val.nil{} e: e
    case Fl.Val.con{_, _} e: e

# the word of a value that is no list is no cell of a list
def one.test(x: Fl.Val, +m: I.Mem(), +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +w: Nt.Wd, no: {No.list(x) == True{} : Bool}, h: Ah.Holds(Re.Tree.of(x), m, new, old, w)) -> Con.test(w, False{}):
  match x no h:
    case Fl.Val.lab{+k} _ h1: leaf.test(Nt.Wd.lab{k}, m, new, old, w, h1, {==})
    case Fl.Val.rfl{} _ h1: leaf.test(Nt.Wd.rfl{}, m, new, old, w, h1, {==})
    case Fl.Val.opq{} _ h1: leaf.test(Nt.Wd.opq{}, m, new, old, w, h1, {==})
    case Fl.Val.tup{+q, +x, +y} _ h1: cell.no(Nt.Cell.pair{q}, Fl.Val.is_data(Fl.Val.tup{q, x, y}), Re.Pair.trees(Re.Tree.of(x), Re.Tree.of(y)), m, new, old, w, +a => +u => {==}, h1)
    case Fl.Val.ctor{+h0, Fl.Val.lab{_}} _ h1: leaf.test(Nt.Wd.ctor{h0}, m, new, old, w, h1, {==})
    case Fl.Val.ctor{+h0, Fl.Val.rfl{}} _ h1: leaf.test(Nt.Wd.ctor{h0}, m, new, old, w, h1, {==})
    case Fl.Val.ctor{+h0, Fl.Val.opq{}} _ h1: leaf.test(Nt.Wd.ctor{h0}, m, new, old, w, h1, {==})
    case Fl.Val.ctor{+h0, Fl.Val.tup{_, _, _}} _ h1: leaf.test(Nt.Wd.ctor{h0}, m, new, old, w, h1, {==})
    case Fl.Val.ctor{+h0, Fl.Val.ctor{_, _}} _ h1: leaf.test(Nt.Wd.ctor{h0}, m, new, old, w, h1, {==})
    case Fl.Val.ctor{+h0, Fl.Val.nat{_}} _ h1: leaf.test(Nt.Wd.ctor{h0}, m, new, old, w, h1, {==})
    case Fl.Val.ctor{+h0, Fl.Val.u32{_}} _ h1: leaf.test(Nt.Wd.ctor{h0}, m, new, old, w, h1, {==})
    case Fl.Val.ctor{+h0, Fl.Val.word{_, _}} _ h1: leaf.test(Nt.Wd.ctor{h0}, m, new, old, w, h1, {==})
    case Fl.Val.ctor{+h0, Fl.Val.odd{_}} _ h1: leaf.test(Nt.Wd.ctor{h0}, m, new, old, w, h1, {==})
    case Fl.Val.ctor{+h0, Fl.Val.fun{_, _}} _ h1: leaf.test(Nt.Wd.ctor{h0}, m, new, old, w, h1, {==})
    case Fl.Val.ctor{+h0, Fl.Val.exp{_, _}} _ h1: leaf.test(Nt.Wd.ctor{h0}, m, new, old, w, h1, {==})
    case Fl.Val.ctor{+h0, Fl.Val.nil{}} _ h1: leaf.test(Nt.Wd.ctor{h0}, m, new, old, w, h1, {==})
    case Fl.Val.ctor{+h0, Fl.Val.con{+x, +y}} _ h1: cell.no(Nt.Cell.ctor{h0, 1n+Fl.Val.length(y)}, Fl.Val.is_data(Fl.Val.ctor{h0, Fl.Val.con{x, y}}), Re.Val.tree(Fl.Val.con{x, y}, True{}), m, new, old, w, +a => +u => {==}, h1)
    case Fl.Val.nat{+n} _ h1: leaf.test(Nt.Wd.nat{n}, m, new, old, w, h1, {==})
    case Fl.Val.u32{U32{+u}} _ h1: leaf.test(Nt.Wd.u32{u}, m, new, old, w, h1, {==})
    case Fl.Val.word{+n, +x} _ h1: leaf.test(Nt.Wd.word{n, x}, m, new, old, w, h1, {==})
    case Fl.Val.odd{+k} _ h1: leaf.test(Nt.Wd.odd{k}, m, new, old, w, h1, {==})
    case Fl.Val.fun{+h0, Fl.Val.lab{_}} _ h1: leaf.test(Nt.Wd.fun{h0}, m, new, old, w, h1, {==})
    case Fl.Val.fun{+h0, Fl.Val.rfl{}} _ h1: leaf.test(Nt.Wd.fun{h0}, m, new, old, w, h1, {==})
    case Fl.Val.fun{+h0, Fl.Val.opq{}} _ h1: leaf.test(Nt.Wd.fun{h0}, m, new, old, w, h1, {==})
    case Fl.Val.fun{+h0, Fl.Val.tup{_, _, _}} _ h1: leaf.test(Nt.Wd.fun{h0}, m, new, old, w, h1, {==})
    case Fl.Val.fun{+h0, Fl.Val.ctor{_, _}} _ h1: leaf.test(Nt.Wd.fun{h0}, m, new, old, w, h1, {==})
    case Fl.Val.fun{+h0, Fl.Val.nat{_}} _ h1: leaf.test(Nt.Wd.fun{h0}, m, new, old, w, h1, {==})
    case Fl.Val.fun{+h0, Fl.Val.u32{_}} _ h1: leaf.test(Nt.Wd.fun{h0}, m, new, old, w, h1, {==})
    case Fl.Val.fun{+h0, Fl.Val.word{_, _}} _ h1: leaf.test(Nt.Wd.fun{h0}, m, new, old, w, h1, {==})
    case Fl.Val.fun{+h0, Fl.Val.odd{_}} _ h1: leaf.test(Nt.Wd.fun{h0}, m, new, old, w, h1, {==})
    case Fl.Val.fun{+h0, Fl.Val.fun{_, _}} _ h1: leaf.test(Nt.Wd.fun{h0}, m, new, old, w, h1, {==})
    case Fl.Val.fun{+h0, Fl.Val.exp{_, _}} _ h1: leaf.test(Nt.Wd.fun{h0}, m, new, old, w, h1, {==})
    case Fl.Val.fun{+h0, Fl.Val.nil{}} _ h1: leaf.test(Nt.Wd.fun{h0}, m, new, old, w, h1, {==})
    case Fl.Val.fun{+h0, Fl.Val.con{+x, +y}} _ h1: cell.no(Nt.Cell.fun{}, False{}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+Fl.Val.length(y), h0}}, Re.Val.tree(Fl.Val.con{x, y}, True{})}, m, new, old, w, +a => +u => {==}, h1)
    case Fl.Val.exp{+h0, Fl.Val.lab{_}} _ h1: leaf.test(Nt.Wd.exp{h0}, m, new, old, w, h1, {==})
    case Fl.Val.exp{+h0, Fl.Val.rfl{}} _ h1: leaf.test(Nt.Wd.exp{h0}, m, new, old, w, h1, {==})
    case Fl.Val.exp{+h0, Fl.Val.opq{}} _ h1: leaf.test(Nt.Wd.exp{h0}, m, new, old, w, h1, {==})
    case Fl.Val.exp{+h0, Fl.Val.tup{_, _, _}} _ h1: leaf.test(Nt.Wd.exp{h0}, m, new, old, w, h1, {==})
    case Fl.Val.exp{+h0, Fl.Val.ctor{_, _}} _ h1: leaf.test(Nt.Wd.exp{h0}, m, new, old, w, h1, {==})
    case Fl.Val.exp{+h0, Fl.Val.nat{_}} _ h1: leaf.test(Nt.Wd.exp{h0}, m, new, old, w, h1, {==})
    case Fl.Val.exp{+h0, Fl.Val.u32{_}} _ h1: leaf.test(Nt.Wd.exp{h0}, m, new, old, w, h1, {==})
    case Fl.Val.exp{+h0, Fl.Val.word{_, _}} _ h1: leaf.test(Nt.Wd.exp{h0}, m, new, old, w, h1, {==})
    case Fl.Val.exp{+h0, Fl.Val.odd{_}} _ h1: leaf.test(Nt.Wd.exp{h0}, m, new, old, w, h1, {==})
    case Fl.Val.exp{+h0, Fl.Val.fun{_, _}} _ h1: leaf.test(Nt.Wd.exp{h0}, m, new, old, w, h1, {==})
    case Fl.Val.exp{+h0, Fl.Val.exp{_, _}} _ h1: leaf.test(Nt.Wd.exp{h0}, m, new, old, w, h1, {==})
    case Fl.Val.exp{+h0, Fl.Val.nil{}} _ h1: leaf.test(Nt.Wd.exp{h0}, m, new, old, w, h1, {==})
    case Fl.Val.exp{+h0, Fl.Val.con{+x, +y}} _ h1: cell.no(Nt.Cell.exp{}, False{}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+Fl.Val.length(y), h0}}, Re.Val.tree(Fl.Val.con{x, y}, True{})}, m, new, old, w, +a => +u => {==}, h1)
    case Fl.Val.nil{} e _: K.ff(Con.test(w, False{}), e)
    case Fl.Val.con{_, _} e _: K.ff(Con.test(w, False{}), e)

def list.ptr(+w: Nt.Wd, h: Hp.Ex(Nat, a => Hp.Ex(Bool, u => {w == Nt.Wd.ptr{Nt.Cell.con{}, False{}, a, u} : Nt.Wd}))) -> Con.test(w, True{}):
  (+a, (+u, +e)) = h
  %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{Nt.Cell.con{}, False{}, a, u}, e) : Con.test(_, True{})
  {==}

def list.test(+a: Fl.Val, +d: Fl.Val, +m: I.Mem(), +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +w: Nt.Wd, cell: Se.Is.cell(Fl.Val.con{a, d}), h: Ah.Holds(Re.Tree.of(Fl.Val.con{a, d}), m, new, old, w)) -> Con.test(w, True{}):
  list.ptr(w, Ah.pointer(Nt.Cell.con{}, False{}, Se.Trees([a, Se.Tail.val(d)]), m, new, old, w, Ah.solid(Nt.Cell.con{}, False{}, Se.Trees([a, Se.Tail.val(d)]), m, new, old, w, {==},
    (%Se.con.tree(a, d, cell) : Ah.Holds(_, m, new, old, w); h))))

def tail.test(d: Fl.Val, +m: I.Mem(), +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +w: Nt.Wd, good: Se.Good(d), cell: Se.Is.cell(Fl.Val.con{Fl.Val.rfl{}, d}), h: Ah.Holds(Re.Tree.of(Se.Tail.val(d)), m, new, old, w)) -> Con.test(w, Se.Tail.is_cell(d)):
  match d good cell h:
    case Fl.Val.lab{+k} _ _ h1: one.test(Fl.Val.lab{k}, m, new, old, w, {==}, h1)
    case Fl.Val.rfl{} _ _ h1: one.test(Fl.Val.rfl{}, m, new, old, w, {==}, h1)
    case Fl.Val.opq{} _ _ h1: one.test(Fl.Val.opq{}, m, new, old, w, {==}, h1)
    case Fl.Val.tup{+q, +x, +y} _ _ h1: one.test(Fl.Val.tup{q, x, y}, m, new, old, w, {==}, h1)
    case Fl.Val.ctor{+k, +ws} _ _ h1: one.test(Fl.Val.ctor{k, ws}, m, new, old, w, {==}, h1)
    case Fl.Val.nat{+n} _ _ h1: one.test(Fl.Val.nat{n}, m, new, old, w, {==}, h1)
    case Fl.Val.u32{+u} _ _ h1: one.test(Fl.Val.u32{u}, m, new, old, w, {==}, h1)
    case Fl.Val.word{+n, +w0} _ _ h1: one.test(Fl.Val.word{n, w0}, m, new, old, w, {==}, h1)
    case Fl.Val.odd{+k} _ _ h1: one.test(Fl.Val.odd{k}, m, new, old, w, {==}, h1)
    case Fl.Val.fun{+f, +ws} _ _ h1: one.test(Fl.Val.fun{f, ws}, m, new, old, w, {==}, h1)
    case Fl.Val.exp{+f, +ws} _ _ h1: one.test(Fl.Val.exp{f, ws}, m, new, old, w, {==}, h1)
    case Fl.Val.nil{} _ e _: K.ff(Con.test(w, False{}), e)
    case Fl.Val.con{+d1, Fl.Val.nil{}} g _ h1: one.test(d1, m, new, old, w, term.no(d1, Se.and.a(Fl.Val.is_term(d1), Re.Val.is_good(d1, Re.Place.value{}), True{}, g)), h1)
    case Fl.Val.con{+d1, Fl.Val.lab{+k}} _ _ h1: list.test(d1, Fl.Val.lab{k}, m, new, old, w, {==}, h1)
    case Fl.Val.con{+d1, Fl.Val.rfl{}} _ _ h1: list.test(d1, Fl.Val.rfl{}, m, new, old, w, {==}, h1)
    case Fl.Val.con{+d1, Fl.Val.opq{}} _ _ h1: list.test(d1, Fl.Val.opq{}, m, new, old, w, {==}, h1)
    case Fl.Val.con{+d1, Fl.Val.tup{+q, +x, +y}} _ _ h1: list.test(d1, Fl.Val.tup{q, x, y}, m, new, old, w, {==}, h1)
    case Fl.Val.con{+d1, Fl.Val.ctor{+k, +ws}} _ _ h1: list.test(d1, Fl.Val.ctor{k, ws}, m, new, old, w, {==}, h1)
    case Fl.Val.con{+d1, Fl.Val.nat{+n}} _ _ h1: list.test(d1, Fl.Val.nat{n}, m, new, old, w, {==}, h1)
    case Fl.Val.con{+d1, Fl.Val.u32{+u}} _ _ h1: list.test(d1, Fl.Val.u32{u}, m, new, old, w, {==}, h1)
    case Fl.Val.con{+d1, Fl.Val.word{+n, +w0}} _ _ h1: list.test(d1, Fl.Val.word{n, w0}, m, new, old, w, {==}, h1)
    case Fl.Val.con{+d1, Fl.Val.odd{+k}} _ _ h1: list.test(d1, Fl.Val.odd{k}, m, new, old, w, {==}, h1)
    case Fl.Val.con{+d1, Fl.Val.fun{+f, +ws}} _ _ h1: list.test(d1, Fl.Val.fun{f, ws}, m, new, old, w, {==}, h1)
    case Fl.Val.con{+d1, Fl.Val.exp{+f, +ws}} _ _ h1: list.test(d1, Fl.Val.exp{f, ws}, m, new, old, w, {==}, h1)
    case Fl.Val.con{+d1, Fl.Val.con{+e1, +e2}} _ _ h1: list.test(d1, Fl.Val.con{e1, e2}, m, new, old, w, {==}, h1)

def Tail.ok(x: Fl.Val, +c: T.Ctx, +m: I.Mem(), +p: Nat, +o: Bool) -> Data:
  match x:
    case Fl.Val.con{_, d}: {Nt.Exp.test.run(Nt.Test.con{}, Nt.Mem.load(m, Hp.Eng.pages(T.C.g(c)), Nt.Wd.ptr{Nt.Cell.con{}, False{}, p, o}, 1n), Some{Nt.Wd.none{}}) == Some{Se.Tail.is_cell(d)} : Maybe<&2, Bool>}
    case _: Unit

def tail.of(+c: T.Ctx, +m: I.Mem(), +d: Fl.Val, +good: Se.Good(d), +cell: Se.Is.cell(Fl.Val.con{Fl.Val.rfl{}, d}), -l: Maybe<&2, Nt.Wd>, h: Hp.Ex(Nt.Wd, w => Gc.And({l == Some{w} : Maybe<&2, Nt.Wd>}, Ah.Holds(Re.Tree.of(Se.Tail.val(d)), m, T.C.new(c), T.C.old(c), w)))) ->
  {Nt.Exp.test.run(Nt.Test.con{}, l, Some{Nt.Wd.none{}}) == Some{Se.Tail.is_cell(d)} : Maybe<&2, Bool>}:
  (+w, (e, k)) = h
  %Equal.sym(Maybe<&2, Nt.Wd>, l, Some{w}, e) : {Nt.Exp.test.run(Nt.Test.con{}, _, Some{Nt.Wd.none{}}) == Some{Se.Tail.is_cell(d)} : Maybe<&2, Bool>}
  tail.test(d, m, T.C.new(c), T.C.old(c), w, good, cell, k)

def tail.ok(x: Fl.Val, +c: T.Ctx, +m: I.Mem(), +p: Nat, +o: Bool, good: Se.Good(x), cell: Se.Is.cell(x), h: Ah.Holds(Ld.Tr(x), m, T.C.new(c), T.C.old(c), Nt.Wd.ptr{Se.Shape(x), Se.Dat(x), p, o})) -> Tail.ok(x, c, m, p, o):
  match x good cell h:
    case Fl.Val.con{+a, +d} +g +k +h1:
      tail.of(c, m, d, Se.and.c(Fl.Val.is_term(a), Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(d, Re.Place.value{}), g), Co.cell.any(a, d, k), Nt.Mem.load(m, Hp.Eng.pages(T.C.g(c)), Nt.Wd.ptr{Nt.Cell.con{}, False{}, p, o}, 1n),
        Ld.loaded(c, m, Fl.Val.con{a, d}, p, o, 1n, Se.Tail.val(d), h1, {==}))
    case Fl.Val.lab{_} _ _ _: Unit{}
    case Fl.Val.rfl{} _ _ _: Unit{}
    case Fl.Val.opq{} _ _ _: Unit{}
    case Fl.Val.tup{_, _, _} _ _ _: Unit{}
    case Fl.Val.ctor{_, _} _ _ _: Unit{}
    case Fl.Val.nat{_} _ _ _: Unit{}
    case Fl.Val.u32{_} _ _ _: Unit{}
    case Fl.Val.word{_, _} _ _ _: Unit{}
    case Fl.Val.odd{_} _ _ _: Unit{}
    case Fl.Val.fun{_, _} _ _ _: Unit{}
    case Fl.Val.exp{_, _} _ _ _: Unit{}
    case Fl.Val.nil{} _ _ _: Unit{}

# The step to the fields
# ----------------------

def last.is(b: Bool, -t: Maybe<&2, Bool>, h: {t == Some{b} : Maybe<&2, Bool>}) -> {Nt.Exp.if.run(t, Some{Nt.Wd.num{2n}}, Some{Nt.Wd.num{4n}}) == Some{Nt.Wd.num{Bool.pick(Nat, b, 2n, 4n)}} : Maybe<&2, Nt.Wd>}:
  match b h:
    case True{} e:
      %Equal.sym(Maybe<&2, Bool>, t, Some{True{}}, e) : {Nt.Exp.if.run(_, Some{Nt.Wd.num{2n}}, Some{Nt.Wd.num{4n}}) == Some{Nt.Wd.num{2n}} : Maybe<&2, Nt.Wd>}
      {==}
    case False{} e:
      %Equal.sym(Maybe<&2, Bool>, t, Some{False{}}, e) : {Nt.Exp.if.run(_, Some{Nt.Wd.num{2n}}, Some{Nt.Wd.num{4n}}) == Some{Nt.Wd.num{4n}} : Maybe<&2, Nt.Wd>}
      {==}

def lt.few(a: Nat, d: Nat, h: {Nat.is_lt(a, 1n+d) == True{} : Bool}) -> Gc.Le(a, d):
  Ld.lt.le(a, 1n+d, h)

def ctor.few(+k: Nm.Name(), +vs: Fl.Val, h: Se.Good(Fl.Val.ctor{k, vs})) -> Gc.Le(Se.Len(Se.List.of(vs)), 15n):
  %Se.ctor.len(vs) : Gc.Le(_, 15n)
  lt.few(Fl.Val.length(vs), 15n, K.and.l(Nat.is_lt(Fl.Val.length(vs), 16n), Re.Val.is_good(vs, Re.Place.fields{}), h))

def first(x: Fl.Val, +c: T.Ctx, good: Se.Good(x), cell: Se.Is.cell(x), +q: Nat, +l: Nat, +t: Nat, +n: Nat, +m: I.Mem(), +p: Nat, +o: Bool, +w: Nt.Wd, +lt: Gc.Le(1n+Nat.add(l, T.C.a(c)), T.C.end(c)), +zt: Gc.Le(T.C.z(c), t), +te: Gc.Le(2n+t, T.C.end(c)), +ew: {Nt.Mem.get(m, t) == Nt.Wd.ptr{Se.Shape(x), Se.Dat(x), p, o} : Nt.Wd}, +ef: {Nt.Mem.get(m, 1n+t) == Nt.Wd.num{0n} : Nt.Wd}, +e0: {Nt.Mem.load(m, Hp.Eng.pages(T.C.g(c)), Nt.Wd.ptr{Se.Shape(x), Se.Dat(x), p, o}, 0n) == Some{w} : Maybe<&2, Nt.Wd>}, +tk: Tail.ok(x, c, m, p, o), +le: Gc.Le(Co.Extra(x), n), +fn: {Nt.Nat.fits(Nat.sub(n, Co.Extra(x))) == True{} : Bool}, +fp: {Nt.Nat.fits(p) == True{} : Bool}) -> {Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), 1n+q, l, 2n+t, n, m) == Ru.Push(c, q, l, 2n+t, Nat.sub(n, Co.Extra(x)), p, Se.Len(Se.Flds(x)), Nt.Wds.set(m, 1n+t, Nt.Wd.num{1n})) : Nt.Res}:
  match x good cell ew e0 tk le fn:
    case Fl.Val.tup{+q0, +a, +d} _ _ +ew +e0 _ +le +fn:
      Ru.first.pair(c, q, l, t, n, m, Fl.Val.is_data(Fl.Val.tup{q0, a, d}), p, o, q0, w, 2n, lt, zt, te, ew, ef, e0, {==}, le, fn, fp)
    case Fl.Val.con{+a, +d} _ _ +ew +e0 +tk +le +fn:
      Ru.first.con(c, q, l, t, n, m, False{}, p, o, w, Bool.pick(Nat, Se.Tail.is_cell(d), 2n, 4n), lt, zt, te, ew, ef, e0, last.is(Se.Tail.is_cell(d), Nt.Exp.test.run(Nt.Test.con{}, Nt.Mem.load(m, Hp.Eng.pages(T.C.g(c)), Nt.Wd.ptr{Nt.Cell.con{}, False{}, p, o}, 1n), Some{Nt.Wd.none{}}), tk), le, fn, fp)
    case Fl.Val.ctor{+k, Fl.Val.con{+a, +d}} +g _ +ew +e0 _ +le +fn:
      +vs = {Fl.Val.con{a, d} : Fl.Val}
      Ru.first.ctor(c, q, l, t, n, m, Fl.Val.is_data(Fl.Val.ctor{k, vs}), p, o, k, 1n+Se.Len(Se.List.of(d)), La.few.fits(1n+Se.Len(Se.List.of(d)), ctor.few(k, vs, g)), w, 1n+Se.Len(Se.List.of(d)), lt, zt, te, ew, ef, e0, {==}, le, fn, fp)
    case Fl.Val.lab{+k9} _ e _ _ _ _ _: K.ff({Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), 1n+q, l, 2n+t, n, m) == Ru.Push(c, q, l, 2n+t, Nat.sub(n, Co.Extra(Fl.Val.lab{k9})), p, Se.Len(Se.Flds(Fl.Val.lab{k9})), Nt.Wds.set(m, 1n+t, Nt.Wd.num{1n})) : Nt.Res}, e)
    case Fl.Val.rfl{} _ e _ _ _ _ _: K.ff({Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), 1n+q, l, 2n+t, n, m) == Ru.Push(c, q, l, 2n+t, Nat.sub(n, Co.Extra(Fl.Val.rfl{})), p, Se.Len(Se.Flds(Fl.Val.rfl{})), Nt.Wds.set(m, 1n+t, Nt.Wd.num{1n})) : Nt.Res}, e)
    case Fl.Val.opq{} _ e _ _ _ _ _: K.ff({Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), 1n+q, l, 2n+t, n, m) == Ru.Push(c, q, l, 2n+t, Nat.sub(n, Co.Extra(Fl.Val.opq{})), p, Se.Len(Se.Flds(Fl.Val.opq{})), Nt.Wds.set(m, 1n+t, Nt.Wd.num{1n})) : Nt.Res}, e)
    case Fl.Val.nat{+n9} _ e _ _ _ _ _: K.ff({Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), 1n+q, l, 2n+t, n, m) == Ru.Push(c, q, l, 2n+t, Nat.sub(n, Co.Extra(Fl.Val.nat{n9})), p, Se.Len(Se.Flds(Fl.Val.nat{n9})), Nt.Wds.set(m, 1n+t, Nt.Wd.num{1n})) : Nt.Res}, e)
    case Fl.Val.u32{+u9} _ e _ _ _ _ _: K.ff({Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), 1n+q, l, 2n+t, n, m) == Ru.Push(c, q, l, 2n+t, Nat.sub(n, Co.Extra(Fl.Val.u32{u9})), p, Se.Len(Se.Flds(Fl.Val.u32{u9})), Nt.Wds.set(m, 1n+t, Nt.Wd.num{1n})) : Nt.Res}, e)
    case Fl.Val.word{+n9, +w9} _ e _ _ _ _ _: K.ff({Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), 1n+q, l, 2n+t, n, m) == Ru.Push(c, q, l, 2n+t, Nat.sub(n, Co.Extra(Fl.Val.word{n9, w9})), p, Se.Len(Se.Flds(Fl.Val.word{n9, w9})), Nt.Wds.set(m, 1n+t, Nt.Wd.num{1n})) : Nt.Res}, e)
    case Fl.Val.odd{+k9} _ e _ _ _ _ _: K.ff({Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), 1n+q, l, 2n+t, n, m) == Ru.Push(c, q, l, 2n+t, Nat.sub(n, Co.Extra(Fl.Val.odd{k9})), p, Se.Len(Se.Flds(Fl.Val.odd{k9})), Nt.Wds.set(m, 1n+t, Nt.Wd.num{1n})) : Nt.Res}, e)
    case Fl.Val.fun{+f9, +ws9} _ e _ _ _ _ _: K.ff({Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), 1n+q, l, 2n+t, n, m) == Ru.Push(c, q, l, 2n+t, Nat.sub(n, Co.Extra(Fl.Val.fun{f9, ws9})), p, Se.Len(Se.Flds(Fl.Val.fun{f9, ws9})), Nt.Wds.set(m, 1n+t, Nt.Wd.num{1n})) : Nt.Res}, e)
    case Fl.Val.exp{+f9, +ws9} _ e _ _ _ _ _: K.ff({Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), 1n+q, l, 2n+t, n, m) == Ru.Push(c, q, l, 2n+t, Nat.sub(n, Co.Extra(Fl.Val.exp{f9, ws9})), p, Se.Len(Se.Flds(Fl.Val.exp{f9, ws9})), Nt.Wds.set(m, 1n+t, Nt.Wd.num{1n})) : Nt.Res}, e)
    case Fl.Val.nil{} _ e _ _ _ _ _: K.ff({Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), 1n+q, l, 2n+t, n, m) == Ru.Push(c, q, l, 2n+t, Nat.sub(n, Co.Extra(Fl.Val.nil{})), p, Se.Len(Se.Flds(Fl.Val.nil{})), Nt.Wds.set(m, 1n+t, Nt.Wd.num{1n})) : Nt.Res}, e)
    case Fl.Val.ctor{+j9, Fl.Val.lab{+k9}} _ e _ _ _ _ _: K.ff({Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), 1n+q, l, 2n+t, n, m) == Ru.Push(c, q, l, 2n+t, Nat.sub(n, Co.Extra(Fl.Val.ctor{j9, Fl.Val.lab{k9}})), p, Se.Len(Se.Flds(Fl.Val.ctor{j9, Fl.Val.lab{k9}})), Nt.Wds.set(m, 1n+t, Nt.Wd.num{1n})) : Nt.Res}, e)
    case Fl.Val.ctor{+j9, Fl.Val.rfl{}} _ e _ _ _ _ _: K.ff({Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), 1n+q, l, 2n+t, n, m) == Ru.Push(c, q, l, 2n+t, Nat.sub(n, Co.Extra(Fl.Val.ctor{j9, Fl.Val.rfl{}})), p, Se.Len(Se.Flds(Fl.Val.ctor{j9, Fl.Val.rfl{}})), Nt.Wds.set(m, 1n+t, Nt.Wd.num{1n})) : Nt.Res}, e)
    case Fl.Val.ctor{+j9, Fl.Val.opq{}} _ e _ _ _ _ _: K.ff({Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), 1n+q, l, 2n+t, n, m) == Ru.Push(c, q, l, 2n+t, Nat.sub(n, Co.Extra(Fl.Val.ctor{j9, Fl.Val.opq{}})), p, Se.Len(Se.Flds(Fl.Val.ctor{j9, Fl.Val.opq{}})), Nt.Wds.set(m, 1n+t, Nt.Wd.num{1n})) : Nt.Res}, e)
    case Fl.Val.ctor{+j9, Fl.Val.tup{+q9, +x9, +y9}} _ e _ _ _ _ _: K.ff({Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), 1n+q, l, 2n+t, n, m) == Ru.Push(c, q, l, 2n+t, Nat.sub(n, Co.Extra(Fl.Val.ctor{j9, Fl.Val.tup{q9, x9, y9}})), p, Se.Len(Se.Flds(Fl.Val.ctor{j9, Fl.Val.tup{q9, x9, y9}})), Nt.Wds.set(m, 1n+t, Nt.Wd.num{1n})) : Nt.Res}, e)
    case Fl.Val.ctor{+j9, Fl.Val.ctor{+k9, +ws9}} _ e _ _ _ _ _: K.ff({Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), 1n+q, l, 2n+t, n, m) == Ru.Push(c, q, l, 2n+t, Nat.sub(n, Co.Extra(Fl.Val.ctor{j9, Fl.Val.ctor{k9, ws9}})), p, Se.Len(Se.Flds(Fl.Val.ctor{j9, Fl.Val.ctor{k9, ws9}})), Nt.Wds.set(m, 1n+t, Nt.Wd.num{1n})) : Nt.Res}, e)
    case Fl.Val.ctor{+j9, Fl.Val.nat{+n9}} _ e _ _ _ _ _: K.ff({Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), 1n+q, l, 2n+t, n, m) == Ru.Push(c, q, l, 2n+t, Nat.sub(n, Co.Extra(Fl.Val.ctor{j9, Fl.Val.nat{n9}})), p, Se.Len(Se.Flds(Fl.Val.ctor{j9, Fl.Val.nat{n9}})), Nt.Wds.set(m, 1n+t, Nt.Wd.num{1n})) : Nt.Res}, e)
    case Fl.Val.ctor{+j9, Fl.Val.u32{+u9}} _ e _ _ _ _ _: K.ff({Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), 1n+q, l, 2n+t, n, m) == Ru.Push(c, q, l, 2n+t, Nat.sub(n, Co.Extra(Fl.Val.ctor{j9, Fl.Val.u32{u9}})), p, Se.Len(Se.Flds(Fl.Val.ctor{j9, Fl.Val.u32{u9}})), Nt.Wds.set(m, 1n+t, Nt.Wd.num{1n})) : Nt.Res}, e)
    case Fl.Val.ctor{+j9, Fl.Val.word{+n9, +w9}} _ e _ _ _ _ _: K.ff({Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), 1n+q, l, 2n+t, n, m) == Ru.Push(c, q, l, 2n+t, Nat.sub(n, Co.Extra(Fl.Val.ctor{j9, Fl.Val.word{n9, w9}})), p, Se.Len(Se.Flds(Fl.Val.ctor{j9, Fl.Val.word{n9, w9}})), Nt.Wds.set(m, 1n+t, Nt.Wd.num{1n})) : Nt.Res}, e)
    case Fl.Val.ctor{+j9, Fl.Val.odd{+k9}} _ e _ _ _ _ _: K.ff({Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), 1n+q, l, 2n+t, n, m) == Ru.Push(c, q, l, 2n+t, Nat.sub(n, Co.Extra(Fl.Val.ctor{j9, Fl.Val.odd{k9}})), p, Se.Len(Se.Flds(Fl.Val.ctor{j9, Fl.Val.odd{k9}})), Nt.Wds.set(m, 1n+t, Nt.Wd.num{1n})) : Nt.Res}, e)
    case Fl.Val.ctor{+j9, Fl.Val.fun{+f9, +ws9}} _ e _ _ _ _ _: K.ff({Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), 1n+q, l, 2n+t, n, m) == Ru.Push(c, q, l, 2n+t, Nat.sub(n, Co.Extra(Fl.Val.ctor{j9, Fl.Val.fun{f9, ws9}})), p, Se.Len(Se.Flds(Fl.Val.ctor{j9, Fl.Val.fun{f9, ws9}})), Nt.Wds.set(m, 1n+t, Nt.Wd.num{1n})) : Nt.Res}, e)
    case Fl.Val.ctor{+j9, Fl.Val.exp{+f9, +ws9}} _ e _ _ _ _ _: K.ff({Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), 1n+q, l, 2n+t, n, m) == Ru.Push(c, q, l, 2n+t, Nat.sub(n, Co.Extra(Fl.Val.ctor{j9, Fl.Val.exp{f9, ws9}})), p, Se.Len(Se.Flds(Fl.Val.ctor{j9, Fl.Val.exp{f9, ws9}})), Nt.Wds.set(m, 1n+t, Nt.Wd.num{1n})) : Nt.Res}, e)
    case Fl.Val.ctor{+j9, Fl.Val.nil{}} _ e _ _ _ _ _: K.ff({Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), 1n+q, l, 2n+t, n, m) == Ru.Push(c, q, l, 2n+t, Nat.sub(n, Co.Extra(Fl.Val.ctor{j9, Fl.Val.nil{}})), p, Se.Len(Se.Flds(Fl.Val.ctor{j9, Fl.Val.nil{}})), Nt.Wds.set(m, 1n+t, Nt.Wd.num{1n})) : Nt.Res}, e)

def first.no(x: Fl.Val, +c: T.Ctx, good: Se.Good(x), cell: Se.Is.cell(x), +q: Nat, +l: Nat, +t: Nat, +n: Nat, +m: I.Mem(), +p: Nat, +o: Bool, +w: Nt.Wd, +lt: Gc.Le(1n+Nat.add(l, T.C.a(c)), T.C.end(c)), +zt: Gc.Le(T.C.z(c), t), +te: Gc.Le(2n+t, T.C.end(c)), +ew: {Nt.Mem.get(m, t) == Nt.Wd.ptr{Se.Shape(x), Se.Dat(x), p, o} : Nt.Wd}, +ef: {Nt.Mem.get(m, 1n+t) == Nt.Wd.num{0n} : Nt.Wd}, +e0: {Nt.Mem.load(m, Hp.Eng.pages(T.C.g(c)), Nt.Wd.ptr{Se.Shape(x), Se.Dat(x), p, o}, 0n) == Some{w} : Maybe<&2, Nt.Wd>}, +tk: Tail.ok(x, c, m, p, o), +less: Gc.Le(1n+n, Co.Extra(x))) -> {Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), 1n+q, l, 2n+t, n, m) == Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, T.C.r(c), T.C.g(c))} : Nt.Res}:
  match x good cell ew e0 tk less:
    case Fl.Val.tup{+q0, +a, +d} _ _ +ew +e0 _ +less:
      Ru.first.pair.no(c, q, l, t, n, m, Fl.Val.is_data(Fl.Val.tup{q0, a, d}), p, o, q0, w, 2n, lt, zt, te, ew, ef, e0, {==}, less)
    case Fl.Val.con{+a, +d} _ _ +ew +e0 +tk +less:
      Ru.first.con.no(c, q, l, t, n, m, False{}, p, o, w, Bool.pick(Nat, Se.Tail.is_cell(d), 2n, 4n), lt, zt, te, ew, ef, e0, last.is(Se.Tail.is_cell(d), Nt.Exp.test.run(Nt.Test.con{}, Nt.Mem.load(m, Hp.Eng.pages(T.C.g(c)), Nt.Wd.ptr{Nt.Cell.con{}, False{}, p, o}, 1n), Some{Nt.Wd.none{}}), tk), less)
    case Fl.Val.ctor{+k, Fl.Val.con{+a, +d}} +g _ +ew +e0 _ +less:
      +vs = {Fl.Val.con{a, d} : Fl.Val}
      Ru.first.ctor.no(c, q, l, t, n, m, Fl.Val.is_data(Fl.Val.ctor{k, vs}), p, o, k, 1n+Se.Len(Se.List.of(d)), La.few.fits(1n+Se.Len(Se.List.of(d)), ctor.few(k, vs, g)), w, 1n+Se.Len(Se.List.of(d)), lt, zt, te, ew, ef, e0, {==}, less)
    case Fl.Val.lab{+k9} _ e _ _ _ _: K.ff({Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), 1n+q, l, 2n+t, n, m) == Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, T.C.r(c), T.C.g(c))} : Nt.Res}, e)
    case Fl.Val.rfl{} _ e _ _ _ _: K.ff({Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), 1n+q, l, 2n+t, n, m) == Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, T.C.r(c), T.C.g(c))} : Nt.Res}, e)
    case Fl.Val.opq{} _ e _ _ _ _: K.ff({Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), 1n+q, l, 2n+t, n, m) == Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, T.C.r(c), T.C.g(c))} : Nt.Res}, e)
    case Fl.Val.nat{+n9} _ e _ _ _ _: K.ff({Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), 1n+q, l, 2n+t, n, m) == Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, T.C.r(c), T.C.g(c))} : Nt.Res}, e)
    case Fl.Val.u32{+u9} _ e _ _ _ _: K.ff({Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), 1n+q, l, 2n+t, n, m) == Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, T.C.r(c), T.C.g(c))} : Nt.Res}, e)
    case Fl.Val.word{+n9, +w9} _ e _ _ _ _: K.ff({Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), 1n+q, l, 2n+t, n, m) == Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, T.C.r(c), T.C.g(c))} : Nt.Res}, e)
    case Fl.Val.odd{+k9} _ e _ _ _ _: K.ff({Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), 1n+q, l, 2n+t, n, m) == Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, T.C.r(c), T.C.g(c))} : Nt.Res}, e)
    case Fl.Val.fun{+f9, +ws9} _ e _ _ _ _: K.ff({Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), 1n+q, l, 2n+t, n, m) == Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, T.C.r(c), T.C.g(c))} : Nt.Res}, e)
    case Fl.Val.exp{+f9, +ws9} _ e _ _ _ _: K.ff({Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), 1n+q, l, 2n+t, n, m) == Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, T.C.r(c), T.C.g(c))} : Nt.Res}, e)
    case Fl.Val.nil{} _ e _ _ _ _: K.ff({Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), 1n+q, l, 2n+t, n, m) == Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, T.C.r(c), T.C.g(c))} : Nt.Res}, e)
    case Fl.Val.ctor{+j9, Fl.Val.lab{+k9}} _ e _ _ _ _: K.ff({Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), 1n+q, l, 2n+t, n, m) == Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, T.C.r(c), T.C.g(c))} : Nt.Res}, e)
    case Fl.Val.ctor{+j9, Fl.Val.rfl{}} _ e _ _ _ _: K.ff({Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), 1n+q, l, 2n+t, n, m) == Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, T.C.r(c), T.C.g(c))} : Nt.Res}, e)
    case Fl.Val.ctor{+j9, Fl.Val.opq{}} _ e _ _ _ _: K.ff({Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), 1n+q, l, 2n+t, n, m) == Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, T.C.r(c), T.C.g(c))} : Nt.Res}, e)
    case Fl.Val.ctor{+j9, Fl.Val.tup{+q9, +x9, +y9}} _ e _ _ _ _: K.ff({Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), 1n+q, l, 2n+t, n, m) == Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, T.C.r(c), T.C.g(c))} : Nt.Res}, e)
    case Fl.Val.ctor{+j9, Fl.Val.ctor{+k9, +ws9}} _ e _ _ _ _: K.ff({Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), 1n+q, l, 2n+t, n, m) == Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, T.C.r(c), T.C.g(c))} : Nt.Res}, e)
    case Fl.Val.ctor{+j9, Fl.Val.nat{+n9}} _ e _ _ _ _: K.ff({Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), 1n+q, l, 2n+t, n, m) == Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, T.C.r(c), T.C.g(c))} : Nt.Res}, e)
    case Fl.Val.ctor{+j9, Fl.Val.u32{+u9}} _ e _ _ _ _: K.ff({Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), 1n+q, l, 2n+t, n, m) == Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, T.C.r(c), T.C.g(c))} : Nt.Res}, e)
    case Fl.Val.ctor{+j9, Fl.Val.word{+n9, +w9}} _ e _ _ _ _: K.ff({Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), 1n+q, l, 2n+t, n, m) == Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, T.C.r(c), T.C.g(c))} : Nt.Res}, e)
    case Fl.Val.ctor{+j9, Fl.Val.odd{+k9}} _ e _ _ _ _: K.ff({Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), 1n+q, l, 2n+t, n, m) == Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, T.C.r(c), T.C.g(c))} : Nt.Res}, e)
    case Fl.Val.ctor{+j9, Fl.Val.fun{+f9, +ws9}} _ e _ _ _ _: K.ff({Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), 1n+q, l, 2n+t, n, m) == Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, T.C.r(c), T.C.g(c))} : Nt.Res}, e)
    case Fl.Val.ctor{+j9, Fl.Val.exp{+f9, +ws9}} _ e _ _ _ _: K.ff({Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), 1n+q, l, 2n+t, n, m) == Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, T.C.r(c), T.C.g(c))} : Nt.Res}, e)
    case Fl.Val.ctor{+j9, Fl.Val.nil{}} _ e _ _ _ _: K.ff({Lf.Run(T.C.fs(c), T.C.b(c), T.C.r(c), T.C.g(c), T.C.a(c), T.C.z(c), 1n+q, l, 2n+t, n, m) == Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, T.C.r(c), T.C.g(c))} : Nt.Res}, e)

def len.one(x: Fl.Val, cell: Se.Is.cell(x)) -> Gc.Le(1n, Se.Len(Se.Flds(x))):
  match x cell:
    case Fl.Val.tup{_, _, _} _: {==}
    case Fl.Val.con{_, _} _: {==}
    case Fl.Val.ctor{_, Fl.Val.con{_, +d}} _: K.le.of_zero(Se.Len(Se.List.of(d)))
    case Fl.Val.lab{+k} e: K.ff(Gc.Le(1n, Se.Len(Se.Flds(Fl.Val.lab{k}))), e)
    case Fl.Val.rfl{} e: K.ff(Gc.Le(1n, Se.Len(Se.Flds(Fl.Val.rfl{}))), e)
    case Fl.Val.opq{} e: K.ff(Gc.Le(1n, Se.Len(Se.Flds(Fl.Val.opq{}))), e)
    case Fl.Val.nat{+n} e: K.ff(Gc.Le(1n, Se.Len(Se.Flds(Fl.Val.nat{n}))), e)
    case Fl.Val.u32{+u} e: K.ff(Gc.Le(1n, Se.Len(Se.Flds(Fl.Val.u32{u}))), e)
    case Fl.Val.word{+n, +w} e: K.ff(Gc.Le(1n, Se.Len(Se.Flds(Fl.Val.word{n, w}))), e)
    case Fl.Val.odd{+k} e: K.ff(Gc.Le(1n, Se.Len(Se.Flds(Fl.Val.odd{k}))), e)
    case Fl.Val.fun{+f, +ws} e: K.ff(Gc.Le(1n, Se.Len(Se.Flds(Fl.Val.fun{f, ws}))), e)
    case Fl.Val.exp{+f, +ws} e: K.ff(Gc.Le(1n, Se.Len(Se.Flds(Fl.Val.exp{f, ws}))), e)
    case Fl.Val.nil{} e: K.ff(Gc.Le(1n, Se.Len(Se.Flds(Fl.Val.nil{}))), e)
    case Fl.Val.ctor{+j, Fl.Val.lab{+k}} e: K.ff(Gc.Le(1n, Se.Len(Se.Flds(Fl.Val.ctor{j, Fl.Val.lab{k}}))), e)
    case Fl.Val.ctor{+j, Fl.Val.rfl{}} e: K.ff(Gc.Le(1n, Se.Len(Se.Flds(Fl.Val.ctor{j, Fl.Val.rfl{}}))), e)
    case Fl.Val.ctor{+j, Fl.Val.opq{}} e: K.ff(Gc.Le(1n, Se.Len(Se.Flds(Fl.Val.ctor{j, Fl.Val.opq{}}))), e)
    case Fl.Val.ctor{+j, Fl.Val.tup{+q, +x, +y}} e: K.ff(Gc.Le(1n, Se.Len(Se.Flds(Fl.Val.ctor{j, Fl.Val.tup{q, x, y}}))), e)
    case Fl.Val.ctor{+j, Fl.Val.ctor{+k, +ws}} e: K.ff(Gc.Le(1n, Se.Len(Se.Flds(Fl.Val.ctor{j, Fl.Val.ctor{k, ws}}))), e)
    case Fl.Val.ctor{+j, Fl.Val.nat{+n}} e: K.ff(Gc.Le(1n, Se.Len(Se.Flds(Fl.Val.ctor{j, Fl.Val.nat{n}}))), e)
    case Fl.Val.ctor{+j, Fl.Val.u32{+u}} e: K.ff(Gc.Le(1n, Se.Len(Se.Flds(Fl.Val.ctor{j, Fl.Val.u32{u}}))), e)
    case Fl.Val.ctor{+j, Fl.Val.word{+n, +w}} e: K.ff(Gc.Le(1n, Se.Len(Se.Flds(Fl.Val.ctor{j, Fl.Val.word{n, w}}))), e)
    case Fl.Val.ctor{+j, Fl.Val.odd{+k}} e: K.ff(Gc.Le(1n, Se.Len(Se.Flds(Fl.Val.ctor{j, Fl.Val.odd{k}}))), e)
    case Fl.Val.ctor{+j, Fl.Val.fun{+f, +ws}} e: K.ff(Gc.Le(1n, Se.Len(Se.Flds(Fl.Val.ctor{j, Fl.Val.fun{f, ws}}))), e)
    case Fl.Val.ctor{+j, Fl.Val.exp{+f, +ws}} e: K.ff(Gc.Le(1n, Se.Len(Se.Flds(Fl.Val.ctor{j, Fl.Val.exp{f, ws}}))), e)
    case Fl.Val.ctor{+j, Fl.Val.nil{}} e: K.ff(Gc.Le(1n, Se.Len(Se.Flds(Fl.Val.ctor{j, Fl.Val.nil{}}))), e)

def five(+e: Nat, +n: Nat) -> {Nat.mul(5n, Nat.add(e, n)) == Nat.add(Nat.add(e, Nat.add(e, Nat.add(e, Nat.add(e, e)))), Nat.mul(5n, n)) : Nat}:
  Li.lineq([e, n], Li.Ex.mul{5n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}}}}, Li.Ex.mul{5n, Li.Ex.v{1n}}}, {==})

def quad(+e: Nat) -> {Nat.mul(4n, e) == Nat.add(e, Nat.add(e, Nat.add(e, e))) : Nat}:
  Li.lineq([e], Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}}}, {==})

# the steps for the fields
def cost.one(+x: Nat, +e: Nat, +y: Nat, +cj: Nat, +rr: Nat, +p: Nat, +fe: Gc.Le(x, e), +h: Gc.Le(Nat.add(4n+cj, Nat.add(Nat.mul(5n, Nat.add(e, y)), rr)), 1n+p)) -> Gc.Le(1n+x, p):
  +h1 = {(%five(e, y) : Gc.Le(Nat.add(4n+cj, Nat.add(_, rr)), 1n+p); h) : Gc.Le(Nat.add(4n+cj, Nat.add(Nat.add(Nat.add(e, Nat.add(e, Nat.add(e, Nat.add(e, e)))), Nat.mul(5n, y)), rr)), 1n+p)}
  L.lin([x, e, Nat.mul(5n, y), cj, rr, p], L.P{L.C{1n}, L.V{0n}}, L.V{5n}, [L.F{L.V{0n}, L.V{1n}}, L.F{L.P{L.P{L.C{4n}, L.V{3n}}, L.P{L.P{L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.V{1n}}}}}, L.V{2n}}, L.V{4n}}}, L.P{L.C{1n}, L.V{5n}}}], (fe, (h1, Unit{})), {==})

def cost.all(+x: Nat, +e: Nat, +y: Nat, +cj: Nat, +rr: Nat, +q: Nat, +fe: Gc.Le(x, e), +h: Gc.Le(Nat.add(4n+cj, Nat.add(Nat.mul(5n, Nat.add(e, y)), rr)), 1n+Nat.add(1n+x, q))) -> Gc.Le(Nat.add(Nat.add(Nat.mul(4n, x), 2n+cj), Nat.add(Nat.mul(5n, y), rr)), q):
  +h1 = {(%five(e, y) : Gc.Le(Nat.add(4n+cj, Nat.add(_, rr)), 1n+Nat.add(1n+x, q)); h) : Gc.Le(Nat.add(4n+cj, Nat.add(Nat.add(Nat.add(e, Nat.add(e, Nat.add(e, Nat.add(e, e)))), Nat.mul(5n, y)), rr)), 1n+Nat.add(1n+x, q))}
  %Equal.sym(Nat, Nat.mul(4n, x), Nat.add(x, Nat.add(x, Nat.add(x, x))), quad(x)) : Gc.Le(Nat.add(Nat.add(_, 2n+cj), Nat.add(Nat.mul(5n, y), rr)), q)
  L.lin([x, e, Nat.mul(5n, y), cj, rr, q], L.P{L.P{L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.V{0n}}}}, L.P{L.C{2n}, L.V{3n}}}, L.P{L.V{2n}, L.V{4n}}}, L.V{5n}, [L.F{L.V{0n}, L.V{1n}}, L.F{L.V{0n}, L.V{1n}}, L.F{L.V{0n}, L.V{1n}}, L.F{L.V{0n}, L.V{1n}}, L.F{L.V{0n}, L.V{1n}}, L.F{L.P{L.P{L.C{4n}, L.V{3n}}, L.P{L.P{L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.V{1n}}}}}, L.V{2n}}, L.V{4n}}}, L.P{L.C{1n}, L.P{L.P{L.C{1n}, L.V{0n}}, L.V{5n}}}}], (fe, (fe, (fe, (fe, (fe, (h1, Unit{})))))), {==})

def words.eq(+x: Nat, +e: Nat, +y: Nat, +own: Nat, +w: Nat, +l: Nat, +a: Gc.Le(1n+e, Nat.add(x, own)), +d: Gc.Le(Nat.add(x, own), 1n+e)) -> {Nat.add(Nat.add(x, Nat.add(own, w)), Nat.add(y, l)) == Nat.add(1n+w, Nat.add(Nat.add(e, y), l)) : Nat}:
  L.le.anti(Nat.add(Nat.add(x, Nat.add(own, w)), Nat.add(y, l)), Nat.add(1n+w, Nat.add(Nat.add(e, y), l)),
    L.lin([x, e, y, own, w, l], L.P{L.P{L.V{0n}, L.P{L.V{3n}, L.V{4n}}}, L.P{L.V{2n}, L.V{5n}}}, L.P{L.P{L.C{1n}, L.V{4n}}, L.P{L.P{L.V{1n}, L.V{2n}}, L.V{5n}}}, [L.F{L.P{L.V{0n}, L.V{3n}}, L.P{L.C{1n}, L.V{1n}}}], (d, Unit{}), {==}),
    L.lin([x, e, y, own, w, l], L.P{L.P{L.C{1n}, L.V{4n}}, L.P{L.P{L.V{1n}, L.V{2n}}, L.V{5n}}}, L.P{L.P{L.V{0n}, L.P{L.V{3n}, L.V{4n}}}, L.P{L.V{2n}, L.V{5n}}}, [L.F{L.P{L.C{1n}, L.V{1n}}, L.P{L.V{0n}, L.V{3n}}}], (a, Unit{}), {==}))

def need.of(u: Bool, +sum: Nat, +own: Nat, +nj: Nat, +l: Nat, +k: Nat, h: I.Cond(u, Gc.Le(Nat.add(Nat.add(Nat.add(own, sum), nj), l), k))) -> I.Cond(u, Gc.Le(Nat.add(Nat.add(sum, Nat.add(own, nj)), l), k)):
  match u h:
    case False{} _: Unit{}
    case True{} +h1: L.lin([sum, own, nj, l, k], L.P{L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, L.V{3n}}, L.V{4n}, [L.F{L.P{L.P{L.P{L.V{1n}, L.V{0n}}, L.V{2n}}, L.V{3n}}, L.V{4n}}], (h1, Unit{}), {==})

def Old(+x: Fl.Val, +js: I.Its()) -> I.Its():
  Con{I.It.old{x}, js}

# the numbers with the fields on the stack
def num.flds(+c: T.Ctx, +x: Fl.Val, +js: I.Its(), +q: Nat, +l: Nat, +y: Nat, +good: Se.Good(x), +cell: Se.Is.cell(x), h: T.Num(c, 1n+Nat.add(1n+Se.Len(Se.Flds(x)), q), Con{I.It.new{S.Entry.val{x}}, js}, l, Nat.add(Co.Extra(x), y))) -> T.Num(c, q, Co.News(Se.Flds(x), Old(x, js)), l, y):
  (+e, (+nd, +st)) = h
  +fs = Se.Flds(x)
  +xe = Co.extra.eq(x, cell)
  ((%e : {Nat.add(T.Words(Co.News(fs, Old(x, js))), Nat.add(y, l)) == _ : Nat};
      %Equal.sym(Nat, T.Words(Co.News(fs, Old(x, js))), Nat.add(Se.Len(fs), T.Words(Old(x, js))), Co.words.news(fs, Old(x, js))) : {Nat.add(_, Nat.add(y, l)) == Nat.add(1n+T.Words(js), Nat.add(Nat.add(Co.Extra(x), y), l)) : Nat};
      words.eq(Se.Len(fs), Co.Extra(x), y, T.Own(x), T.Words(js), l, L.le.eq(1n+Co.Extra(x), Nat.add(Se.Len(fs), T.Own(x)), xe), L.eq.le(Nat.add(Se.Len(fs), T.Own(x)), 1n+Co.Extra(x), xe))),
    ((%Equal.sym(Nat, T.Need(Co.News(fs, Old(x, js))), Nat.add(Co.Sum(fs), T.Need(Old(x, js))), Co.need.news(fs, Old(x, js))) : I.Cond(T.C.u(c), Gc.Le(Nat.add(_, l), T.C.k(c)));
      need.of(T.C.u(c), Co.Sum(fs), T.Own(x), T.Need(js), l, T.C.k(c), (%Co.need.is(x, good, cell) : I.Cond(T.C.u(c), Gc.Le(Nat.add(Nat.add(_, T.Need(js)), l), T.C.k(c))); nd))),
    (%Equal.sym(Nat, T.Cost(Co.News(fs, Old(x, js))), Nat.add(Co.Four(fs), T.Cost(Old(x, js))), Co.cost.news(fs, Old(x, js))) : Gc.Le(Nat.add(_, T.Last(c, y)), q);
      %Equal.sym(Nat, Co.Four(fs), Nat.mul(4n, Se.Len(fs)), Co.four.is(fs)) : Gc.Le(Nat.add(Nat.add(_, 2n+T.Cost(js)), T.Last(c, y)), q);
      cost.all(Se.Len(fs), Co.Extra(x), y, T.Cost(js), Nat.add(4n, Ns.Names.count(T.C.ns(c))), q, Co.extra.len(x, cell), st))))

# there is no room, so not all can go over
def full.of(u: Bool, +e: Nat, +own: Nat, +sum: Nat, +x: Nat, +nj: Nat, +wj: Nat, +n: Nat, +l: Nat, +k: Nat, +less: Gc.Le(1n+n, e), +xe: Gc.Le(1n+e, Nat.add(x, own)), +xs: Gc.Le(x, sum), +wn: Gc.Le(wj, nj), +ke: Gc.Le(k, Nat.add(1n+wj, Nat.add(n, l))),
  h: I.Cond(u, Gc.Le(Nat.add(Nat.add(Nat.add(own, sum), nj), l), k))) -> I.Cond(u, Empty):
  match u h:
    case False{} _: Unit{}
    case True{} +h1:
      K.ff(Empty, L.lin([e, own, sum, x, nj, wj, n, l, k], L.C{1n}, L.C{0n}, [L.F{L.P{L.C{1n}, L.V{6n}}, L.V{0n}}, L.F{L.P{L.C{1n}, L.V{0n}}, L.P{L.V{3n}, L.V{1n}}}, L.F{L.V{3n}, L.V{2n}}, L.F{L.V{5n}, L.V{4n}}, L.F{L.V{8n}, L.P{L.P{L.C{1n}, L.V{5n}}, L.P{L.V{6n}, L.V{7n}}}}, L.F{L.P{L.P{L.P{L.V{1n}, L.V{2n}}, L.V{4n}}, L.V{7n}}, L.V{8n}}], (less, (xe, (xs, (wn, (ke, (h1, Unit{})))))), {==}))

def full(+c: T.Ctx, +x: Fl.Val, +js: I.Its(), +q: Nat, +l: Nat, +n: Nat, +good: Se.Good(x), +cell: Se.Is.cell(x), +less: Gc.Le(1n+n, Co.Extra(x)), h: T.Num(c, q, Con{I.It.new{S.Entry.val{x}}, js}, l, n)) -> I.Cond(T.C.u(c), Empty):
  (+e, (+nd, _)) = h
  full.of(T.C.u(c), Co.Extra(x), T.Own(x), Co.Sum(Se.Flds(x)), Se.Len(Se.Flds(x)), T.Need(js), T.Words(js), n, l, T.C.k(c), less, L.le.eq(1n+Co.Extra(x), Nat.add(Se.Len(Se.Flds(x)), T.Own(x)), Co.extra.eq(x, cell)), Co.sum.len(Se.Flds(x)), Co.need.words(js), L.eq.le(T.C.k(c), Nat.add(1n+T.Words(js), Nat.add(n, l)), e),
    (%Co.need.is(x, good, cell) : I.Cond(T.C.u(c), Gc.Le(Nat.add(Nat.add(_, T.Need(js)), l), T.C.k(c))); nd))
