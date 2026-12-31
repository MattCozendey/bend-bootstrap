# roles: what the words of a value mean together
# ===============================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../Pair/body.bend as B
import ../names.bend as Nm
import ../block.bend as Bl
import ./block_spec.bend as S
import ./block_items.bend as I
import ./block_mean.bend as Me

def Got() -> Data:
  Maybe<&2, B.Got>

def Vals() -> Data:
  List<&2, Fl.Val>

# Fields
# ------

# the last word of the cell of a list: a list of one value is this value
def Tail.val(b: Fl.Val) -> Fl.Val:
  match b:
    case Fl.Val.con{c, Fl.Val.nil{}}:
      c
    case v:
      v

# it is the cell of a list
def Tail.is_cell(b: Fl.Val) -> Bool:
  match b:
    case Fl.Val.con{_, Fl.Val.nil{}}:
      False{}
    case Fl.Val.con{_, _}:
      True{}
    case _:
      False{}

def List.of(vs: Fl.Val) -> Vals():
  match vs:
    case Fl.Val.con{a, b}:
      Con{a, List.of(b)}
    case _:
      Nil{}

# the values that the words of the cell of x hold
def Flds(x: Fl.Val) -> Vals():
  match x:
    case Fl.Val.tup{_, a, b}:
      [a, b]
    case Fl.Val.ctor{_, vs}:
      List.of(vs)
    case Fl.Val.con{a, b}:
      [a, Tail.val(b)]
    case _:
      Nil{}

def Len(fs: Vals()) -> Nat:
  List.length(&2, Fl.Val, fs)

def Shape(x: Fl.Val) -> Nt.Cell:
  match x:
    case Fl.Val.tup{q, _, _}:
      Nt.Cell.pair{q}
    case Fl.Val.ctor{k, vs}:
      Nt.Cell.ctor{k, Len(List.of(vs))}
    case _:
      Nt.Cell.con{}

def Dat(x: Fl.Val) -> Bool:
  match x:
    case Fl.Val.con{_, _}:
      False{}
    case v:
      Fl.Val.is_data(v)

def Trees(fs: Vals()) -> Gc.Tree:
  match fs:
    case Nil{}:
      Gc.Tree.nil{}
    case Con{f, rest}:
      Gc.Tree.con{Re.Tree.of(f), Trees(rest)}

def Good(x: Fl.Val) -> Data:
  {Re.Val.is_good(x, Re.Place.value{}) == True{} : Bool}

def Term(x: Fl.Val) -> Data:
  {Fl.Val.is_term(x) == True{} : Bool}

# the row of x is that of x itself
def Same(x: Fl.Val) -> Data:
  {S.Val.sent(x) == x : Fl.Val}

def Goods(fs: Vals()) -> Data:
  match fs:
    case Nil{}:
      Unit
    case Con{+f, rest}:
      Gc.And(Good(f), Goods(rest))

def Sames(fs: Vals()) -> Data:
  match fs:
    case Nil{}:
      Unit
    case Con{+f, rest}:
      Gc.And(Same(f), Sames(rest))

def term.same(x: Fl.Val, h: Term(x)) -> Same(x):
  match x h:
    case Fl.Val.lab{_} _: {==}
    case Fl.Val.rfl{} _: {==}
    case Fl.Val.opq{} _: {==}
    case Fl.Val.tup{_, _, _} _: {==}
    case Fl.Val.ctor{_, _} _: {==}
    case Fl.Val.nat{_} _: {==}
    case Fl.Val.u32{_} _: {==}
    case Fl.Val.word{_, _} _: {==}
    case Fl.Val.odd{+k} e: K.ff(Same(Fl.Val.odd{k}), e)
    case Fl.Val.fun{_, _} _: {==}
    case Fl.Val.exp{_, _} _: {==}
    case Fl.Val.nil{} e: K.ff(Same(Fl.Val.nil{}), e)
    case Fl.Val.con{+a, +b} e: K.ff(Same(Fl.Val.con{a, b}), e)

def and.a(+a: Bool, +b: Bool, +c: Bool, +h: {a && b && c == True{} : Bool}) -> {a == True{} : Bool}: K.and.l(a, b, K.and.l(a && b, c, h))
def and.b(+a: Bool, +b: Bool, +c: Bool, +h: {a && b && c == True{} : Bool}) -> {b == True{} : Bool}: K.and.r(a, b, K.and.l(a && b, c, h))
def and.c(+a: Bool, +b: Bool, +c: Bool, +h: {a && b && c == True{} : Bool}) -> {c == True{} : Bool}: K.and.r(a && b, c, h)

def Fields.good(vs: Fl.Val) -> Data:
  {Re.Val.is_good(vs, Re.Place.fields{}) == True{} : Bool}

# a constructor
# -------------

def ctor.trees(vs: Fl.Val, h: Fields.good(vs)) -> {Re.Val.tree(vs, True{}) == Trees(List.of(vs)) : Gc.Tree}:
  match vs h:
    case Fl.Val.lab{+k} e: K.ff({Re.Val.tree(Fl.Val.lab{k}, True{}) == Trees(List.of(Fl.Val.lab{k})) : Gc.Tree}, e)
    case Fl.Val.rfl{} e: K.ff({Re.Val.tree(Fl.Val.rfl{}, True{}) == Trees(List.of(Fl.Val.rfl{})) : Gc.Tree}, e)
    case Fl.Val.opq{} e: K.ff({Re.Val.tree(Fl.Val.opq{}, True{}) == Trees(List.of(Fl.Val.opq{})) : Gc.Tree}, e)
    case Fl.Val.tup{+q, +x, +y} e: K.ff({Re.Val.tree(Fl.Val.tup{q, x, y}, True{}) == Trees(List.of(Fl.Val.tup{q, x, y})) : Gc.Tree}, e)
    case Fl.Val.ctor{+k, +ws} e: K.ff({Re.Val.tree(Fl.Val.ctor{k, ws}, True{}) == Trees(List.of(Fl.Val.ctor{k, ws})) : Gc.Tree}, e)
    case Fl.Val.nat{+n} e: K.ff({Re.Val.tree(Fl.Val.nat{n}, True{}) == Trees(List.of(Fl.Val.nat{n})) : Gc.Tree}, e)
    case Fl.Val.u32{+u} e: K.ff({Re.Val.tree(Fl.Val.u32{u}, True{}) == Trees(List.of(Fl.Val.u32{u})) : Gc.Tree}, e)
    case Fl.Val.word{+n, +w} e: K.ff({Re.Val.tree(Fl.Val.word{n, w}, True{}) == Trees(List.of(Fl.Val.word{n, w})) : Gc.Tree}, e)
    case Fl.Val.odd{+k} e: K.ff({Re.Val.tree(Fl.Val.odd{k}, True{}) == Trees(List.of(Fl.Val.odd{k})) : Gc.Tree}, e)
    case Fl.Val.fun{+f, +ws} e: K.ff({Re.Val.tree(Fl.Val.fun{f, ws}, True{}) == Trees(List.of(Fl.Val.fun{f, ws})) : Gc.Tree}, e)
    case Fl.Val.exp{+f, +ws} e: K.ff({Re.Val.tree(Fl.Val.exp{f, ws}, True{}) == Trees(List.of(Fl.Val.exp{f, ws})) : Gc.Tree}, e)
    case Fl.Val.nil{} _: {==}
    case Fl.Val.con{+a, +b} e:
      Equal.cong(Gc.Tree, Gc.Tree, t => Gc.Tree.con{Re.Tree.of(a), t}, Re.Val.tree(b, True{}), Trees(List.of(b)), ctor.trees(b, and.c(Fl.Val.is_term(a), Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.fields{}), e)))

def ctor.len(vs: Fl.Val) -> {Fl.Val.length(vs) == Len(List.of(vs)) : Nat}:
  match vs:
    case Fl.Val.lab{k}: {==}
    case Fl.Val.rfl{}: {==}
    case Fl.Val.opq{}: {==}
    case Fl.Val.tup{q, x, y}: {==}
    case Fl.Val.ctor{k, ws}: {==}
    case Fl.Val.nat{n}: {==}
    case Fl.Val.u32{u}: {==}
    case Fl.Val.word{n, w}: {==}
    case Fl.Val.odd{k}: {==}
    case Fl.Val.fun{f, ws}: {==}
    case Fl.Val.exp{f, ws}: {==}
    case Fl.Val.nil{}: {==}
    case Fl.Val.con{_, +b}: Equal.cong(Nat, Nat, n => 1n+n, Fl.Val.length(b), Len(List.of(b)), ctor.len(b))

def ctor.fields(vs: Fl.Val, h: Fields.good(vs)) -> Gc.And(Goods(List.of(vs)), Sames(List.of(vs))):
  match vs h:
    case Fl.Val.lab{+k} e: K.ff(Gc.And(Goods(List.of(Fl.Val.lab{k})), Sames(List.of(Fl.Val.lab{k}))), e)
    case Fl.Val.rfl{} e: K.ff(Gc.And(Goods(List.of(Fl.Val.rfl{})), Sames(List.of(Fl.Val.rfl{}))), e)
    case Fl.Val.opq{} e: K.ff(Gc.And(Goods(List.of(Fl.Val.opq{})), Sames(List.of(Fl.Val.opq{}))), e)
    case Fl.Val.tup{+q, +x, +y} e: K.ff(Gc.And(Goods(List.of(Fl.Val.tup{q, x, y})), Sames(List.of(Fl.Val.tup{q, x, y}))), e)
    case Fl.Val.ctor{+k, +ws} e: K.ff(Gc.And(Goods(List.of(Fl.Val.ctor{k, ws})), Sames(List.of(Fl.Val.ctor{k, ws}))), e)
    case Fl.Val.nat{+n} e: K.ff(Gc.And(Goods(List.of(Fl.Val.nat{n})), Sames(List.of(Fl.Val.nat{n}))), e)
    case Fl.Val.u32{+u} e: K.ff(Gc.And(Goods(List.of(Fl.Val.u32{u})), Sames(List.of(Fl.Val.u32{u}))), e)
    case Fl.Val.word{+n, +w} e: K.ff(Gc.And(Goods(List.of(Fl.Val.word{n, w})), Sames(List.of(Fl.Val.word{n, w}))), e)
    case Fl.Val.odd{+k} e: K.ff(Gc.And(Goods(List.of(Fl.Val.odd{k})), Sames(List.of(Fl.Val.odd{k}))), e)
    case Fl.Val.fun{+f, +ws} e: K.ff(Gc.And(Goods(List.of(Fl.Val.fun{f, ws})), Sames(List.of(Fl.Val.fun{f, ws}))), e)
    case Fl.Val.exp{+f, +ws} e: K.ff(Gc.And(Goods(List.of(Fl.Val.exp{f, ws})), Sames(List.of(Fl.Val.exp{f, ws}))), e)
    case Fl.Val.nil{} _: (Unit{}, Unit{})
    case Fl.Val.con{+a, +b} +e:
      +ih = {ctor.fields(b, and.c(Fl.Val.is_term(a), Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.fields{}), e)) : Gc.And(Goods(List.of(b)), Sames(List.of(b)))}
      ((and.b(Fl.Val.is_term(a), Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.fields{}), e), L.fst(Goods(List.of(b)), Sames(List.of(b)), ih)), (term.same(a, and.a(Fl.Val.is_term(a), Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.fields{}), e)), L.snd(Goods(List.of(b)), Sames(List.of(b)), ih)))

# A value with a cell
# -------------------

def Is.cell(x: Fl.Val) -> Data:
  {I.Val.is_cell(x) == True{} : Bool}

def con.tree(+a: Fl.Val, b: Fl.Val, h: Is.cell(Fl.Val.con{a, b})) -> {Re.Tree.of(Fl.Val.con{a, b}) == Gc.Tree.cell{Nt.Cell.con{}, False{}, Trees([a, Tail.val(b)])} : Gc.Tree}:
  match b h:
    case Fl.Val.lab{+k} e: {==}
    case Fl.Val.rfl{} e: {==}
    case Fl.Val.opq{} e: {==}
    case Fl.Val.tup{+q, +x, +y} e: {==}
    case Fl.Val.ctor{+k, +ws} e: {==}
    case Fl.Val.nat{+n} e: {==}
    case Fl.Val.u32{+u} e: {==}
    case Fl.Val.word{+n, +w} e: {==}
    case Fl.Val.odd{+k} e: {==}
    case Fl.Val.fun{+f, +ws} e: {==}
    case Fl.Val.exp{+f, +ws} e: {==}
    case Fl.Val.nil{} e: K.ff({Re.Tree.of(Fl.Val.con{a, Fl.Val.nil{}}) == Gc.Tree.cell{Nt.Cell.con{}, False{}, Trees([a, Tail.val(Fl.Val.nil{})])} : Gc.Tree}, e)
    case Fl.Val.con{+c, Fl.Val.nil{}} e: {==}
    case Fl.Val.con{+c, Fl.Val.lab{+k}} e: {==}
    case Fl.Val.con{+c, Fl.Val.rfl{}} e: {==}
    case Fl.Val.con{+c, Fl.Val.opq{}} e: {==}
    case Fl.Val.con{+c, Fl.Val.tup{+q, +x, +y}} e: {==}
    case Fl.Val.con{+c, Fl.Val.ctor{+k, +ws}} e: {==}
    case Fl.Val.con{+c, Fl.Val.nat{+n}} e: {==}
    case Fl.Val.con{+c, Fl.Val.u32{+u}} e: {==}
    case Fl.Val.con{+c, Fl.Val.word{+n, +w}} e: {==}
    case Fl.Val.con{+c, Fl.Val.odd{+k}} e: {==}
    case Fl.Val.con{+c, Fl.Val.fun{+f, +ws}} e: {==}
    case Fl.Val.con{+c, Fl.Val.exp{+f, +ws}} e: {==}
    case Fl.Val.con{+c, Fl.Val.con{+d1, +d2}} e: {==}

# FACT: the tree of a value with a cell is the cell of its fields
def tree.is(x: Fl.Val, +good: Good(x), +cell: Is.cell(x)) -> {Re.Tree.of(x) == Gc.Tree.cell{Shape(x), Dat(x), Trees(Flds(x))} : Gc.Tree}:
  match x good cell:
    case Fl.Val.tup{_, _, _} _ _: {==}
    case Fl.Val.con{+a, +b} _ e: con.tree(a, b, e)
    case Fl.Val.ctor{+k, Fl.Val.con{+a, +b}} g _:
      +vs = {Fl.Val.con{a, b} : Fl.Val}
      +d = Fl.Val.is_data(Fl.Val.ctor{k, vs})
      +e1 = ctor.trees(vs, K.and.r(Nat.is_lt(Fl.Val.length(vs), 16n), Re.Val.is_good(vs, Re.Place.fields{}), g))
      +e2 = ctor.len(vs)
      %Equal.sym(Gc.Tree, Re.Val.tree(vs, True{}), Trees(List.of(vs)), e1) : {Re.Ctor.tree(Fl.Val.length(vs), k, d, _) == Gc.Tree.cell{Nt.Cell.ctor{k, Len(List.of(vs))}, d, Trees(List.of(vs))} : Gc.Tree}
      %Equal.sym(Nat, Fl.Val.length(vs), Len(List.of(vs)), e2) : {Re.Ctor.tree(_, k, d, Trees(List.of(vs))) == Gc.Tree.cell{Nt.Cell.ctor{k, Len(List.of(vs))}, d, Trees(List.of(vs))} : Gc.Tree}
      {==}
    case Fl.Val.lab{+k} _ e: K.ff({Re.Tree.of(Fl.Val.lab{k}) == Gc.Tree.cell{Shape(Fl.Val.lab{k}), Dat(Fl.Val.lab{k}), Trees(Flds(Fl.Val.lab{k}))} : Gc.Tree}, e)
    case Fl.Val.rfl{} _ e: K.ff({Re.Tree.of(Fl.Val.rfl{}) == Gc.Tree.cell{Shape(Fl.Val.rfl{}), Dat(Fl.Val.rfl{}), Trees(Flds(Fl.Val.rfl{}))} : Gc.Tree}, e)
    case Fl.Val.opq{} _ e: K.ff({Re.Tree.of(Fl.Val.opq{}) == Gc.Tree.cell{Shape(Fl.Val.opq{}), Dat(Fl.Val.opq{}), Trees(Flds(Fl.Val.opq{}))} : Gc.Tree}, e)
    case Fl.Val.nat{+n} _ e: K.ff({Re.Tree.of(Fl.Val.nat{n}) == Gc.Tree.cell{Shape(Fl.Val.nat{n}), Dat(Fl.Val.nat{n}), Trees(Flds(Fl.Val.nat{n}))} : Gc.Tree}, e)
    case Fl.Val.u32{+u} _ e: K.ff({Re.Tree.of(Fl.Val.u32{u}) == Gc.Tree.cell{Shape(Fl.Val.u32{u}), Dat(Fl.Val.u32{u}), Trees(Flds(Fl.Val.u32{u}))} : Gc.Tree}, e)
    case Fl.Val.word{+n, +w} _ e: K.ff({Re.Tree.of(Fl.Val.word{n, w}) == Gc.Tree.cell{Shape(Fl.Val.word{n, w}), Dat(Fl.Val.word{n, w}), Trees(Flds(Fl.Val.word{n, w}))} : Gc.Tree}, e)
    case Fl.Val.odd{+k} _ e: K.ff({Re.Tree.of(Fl.Val.odd{k}) == Gc.Tree.cell{Shape(Fl.Val.odd{k}), Dat(Fl.Val.odd{k}), Trees(Flds(Fl.Val.odd{k}))} : Gc.Tree}, e)
    case Fl.Val.fun{+f, +ws} _ e: K.ff({Re.Tree.of(Fl.Val.fun{f, ws}) == Gc.Tree.cell{Shape(Fl.Val.fun{f, ws}), Dat(Fl.Val.fun{f, ws}), Trees(Flds(Fl.Val.fun{f, ws}))} : Gc.Tree}, e)
    case Fl.Val.exp{+f, +ws} _ e: K.ff({Re.Tree.of(Fl.Val.exp{f, ws}) == Gc.Tree.cell{Shape(Fl.Val.exp{f, ws}), Dat(Fl.Val.exp{f, ws}), Trees(Flds(Fl.Val.exp{f, ws}))} : Gc.Tree}, e)
    case Fl.Val.nil{} _ e: K.ff({Re.Tree.of(Fl.Val.nil{}) == Gc.Tree.cell{Shape(Fl.Val.nil{}), Dat(Fl.Val.nil{}), Trees(Flds(Fl.Val.nil{}))} : Gc.Tree}, e)
    case Fl.Val.ctor{+j, Fl.Val.lab{+k}} _ e: K.ff({Re.Tree.of(Fl.Val.ctor{j, Fl.Val.lab{k}}) == Gc.Tree.cell{Shape(Fl.Val.ctor{j, Fl.Val.lab{k}}), Dat(Fl.Val.ctor{j, Fl.Val.lab{k}}), Trees(Flds(Fl.Val.ctor{j, Fl.Val.lab{k}}))} : Gc.Tree}, e)
    case Fl.Val.ctor{+j, Fl.Val.rfl{}} _ e: K.ff({Re.Tree.of(Fl.Val.ctor{j, Fl.Val.rfl{}}) == Gc.Tree.cell{Shape(Fl.Val.ctor{j, Fl.Val.rfl{}}), Dat(Fl.Val.ctor{j, Fl.Val.rfl{}}), Trees(Flds(Fl.Val.ctor{j, Fl.Val.rfl{}}))} : Gc.Tree}, e)
    case Fl.Val.ctor{+j, Fl.Val.opq{}} _ e: K.ff({Re.Tree.of(Fl.Val.ctor{j, Fl.Val.opq{}}) == Gc.Tree.cell{Shape(Fl.Val.ctor{j, Fl.Val.opq{}}), Dat(Fl.Val.ctor{j, Fl.Val.opq{}}), Trees(Flds(Fl.Val.ctor{j, Fl.Val.opq{}}))} : Gc.Tree}, e)
    case Fl.Val.ctor{+j, Fl.Val.tup{+q, +x, +y}} _ e: K.ff({Re.Tree.of(Fl.Val.ctor{j, Fl.Val.tup{q, x, y}}) == Gc.Tree.cell{Shape(Fl.Val.ctor{j, Fl.Val.tup{q, x, y}}), Dat(Fl.Val.ctor{j, Fl.Val.tup{q, x, y}}), Trees(Flds(Fl.Val.ctor{j, Fl.Val.tup{q, x, y}}))} : Gc.Tree}, e)
    case Fl.Val.ctor{+j, Fl.Val.ctor{+k, +ws}} _ e: K.ff({Re.Tree.of(Fl.Val.ctor{j, Fl.Val.ctor{k, ws}}) == Gc.Tree.cell{Shape(Fl.Val.ctor{j, Fl.Val.ctor{k, ws}}), Dat(Fl.Val.ctor{j, Fl.Val.ctor{k, ws}}), Trees(Flds(Fl.Val.ctor{j, Fl.Val.ctor{k, ws}}))} : Gc.Tree}, e)
    case Fl.Val.ctor{+j, Fl.Val.nat{+n}} _ e: K.ff({Re.Tree.of(Fl.Val.ctor{j, Fl.Val.nat{n}}) == Gc.Tree.cell{Shape(Fl.Val.ctor{j, Fl.Val.nat{n}}), Dat(Fl.Val.ctor{j, Fl.Val.nat{n}}), Trees(Flds(Fl.Val.ctor{j, Fl.Val.nat{n}}))} : Gc.Tree}, e)
    case Fl.Val.ctor{+j, Fl.Val.u32{+u}} _ e: K.ff({Re.Tree.of(Fl.Val.ctor{j, Fl.Val.u32{u}}) == Gc.Tree.cell{Shape(Fl.Val.ctor{j, Fl.Val.u32{u}}), Dat(Fl.Val.ctor{j, Fl.Val.u32{u}}), Trees(Flds(Fl.Val.ctor{j, Fl.Val.u32{u}}))} : Gc.Tree}, e)
    case Fl.Val.ctor{+j, Fl.Val.word{+n, +w}} _ e: K.ff({Re.Tree.of(Fl.Val.ctor{j, Fl.Val.word{n, w}}) == Gc.Tree.cell{Shape(Fl.Val.ctor{j, Fl.Val.word{n, w}}), Dat(Fl.Val.ctor{j, Fl.Val.word{n, w}}), Trees(Flds(Fl.Val.ctor{j, Fl.Val.word{n, w}}))} : Gc.Tree}, e)
    case Fl.Val.ctor{+j, Fl.Val.odd{+k}} _ e: K.ff({Re.Tree.of(Fl.Val.ctor{j, Fl.Val.odd{k}}) == Gc.Tree.cell{Shape(Fl.Val.ctor{j, Fl.Val.odd{k}}), Dat(Fl.Val.ctor{j, Fl.Val.odd{k}}), Trees(Flds(Fl.Val.ctor{j, Fl.Val.odd{k}}))} : Gc.Tree}, e)
    case Fl.Val.ctor{+j, Fl.Val.fun{+f, +ws}} _ e: K.ff({Re.Tree.of(Fl.Val.ctor{j, Fl.Val.fun{f, ws}}) == Gc.Tree.cell{Shape(Fl.Val.ctor{j, Fl.Val.fun{f, ws}}), Dat(Fl.Val.ctor{j, Fl.Val.fun{f, ws}}), Trees(Flds(Fl.Val.ctor{j, Fl.Val.fun{f, ws}}))} : Gc.Tree}, e)
    case Fl.Val.ctor{+j, Fl.Val.exp{+f, +ws}} _ e: K.ff({Re.Tree.of(Fl.Val.ctor{j, Fl.Val.exp{f, ws}}) == Gc.Tree.cell{Shape(Fl.Val.ctor{j, Fl.Val.exp{f, ws}}), Dat(Fl.Val.ctor{j, Fl.Val.exp{f, ws}}), Trees(Flds(Fl.Val.ctor{j, Fl.Val.exp{f, ws}}))} : Gc.Tree}, e)
    case Fl.Val.ctor{+j, Fl.Val.nil{}} _ e: K.ff({Re.Tree.of(Fl.Val.ctor{j, Fl.Val.nil{}}) == Gc.Tree.cell{Shape(Fl.Val.ctor{j, Fl.Val.nil{}}), Dat(Fl.Val.ctor{j, Fl.Val.nil{}}), Trees(Flds(Fl.Val.ctor{j, Fl.Val.nil{}}))} : Gc.Tree}, e)

def con.good(+a: Fl.Val, b: Fl.Val, +ga: Good(a), gb: Good(b), h: Is.cell(Fl.Val.con{a, b})) -> Goods([a, Tail.val(b)]):
  match b gb h:
    case Fl.Val.lab{+k} g _: (ga, (g, Unit{}))
    case Fl.Val.rfl{} g _: (ga, (g, Unit{}))
    case Fl.Val.opq{} g _: (ga, (g, Unit{}))
    case Fl.Val.tup{+q, +x, +y} g _: (ga, (g, Unit{}))
    case Fl.Val.ctor{+k, +ws} g _: (ga, (g, Unit{}))
    case Fl.Val.nat{+n} g _: (ga, (g, Unit{}))
    case Fl.Val.u32{+u} g _: (ga, (g, Unit{}))
    case Fl.Val.word{+n, +w} g _: (ga, (g, Unit{}))
    case Fl.Val.odd{+k} g _: (ga, (g, Unit{}))
    case Fl.Val.fun{+f, +ws} g _: (ga, (g, Unit{}))
    case Fl.Val.exp{+f, +ws} g _: (ga, (g, Unit{}))
    case Fl.Val.nil{} _ e: K.ff(Goods([a, Tail.val(Fl.Val.nil{})]), e)
    case Fl.Val.con{+c, Fl.Val.nil{}} g _: (ga, (and.b(Fl.Val.is_term(c), Re.Val.is_good(c, Re.Place.value{}), True{}, g), Unit{}))
    case Fl.Val.con{+c, Fl.Val.lab{+k}} g _: (ga, (g, Unit{}))
    case Fl.Val.con{+c, Fl.Val.rfl{}} g _: (ga, (g, Unit{}))
    case Fl.Val.con{+c, Fl.Val.opq{}} g _: (ga, (g, Unit{}))
    case Fl.Val.con{+c, Fl.Val.tup{+q, +x, +y}} g _: (ga, (g, Unit{}))
    case Fl.Val.con{+c, Fl.Val.ctor{+k, +ws}} g _: (ga, (g, Unit{}))
    case Fl.Val.con{+c, Fl.Val.nat{+n}} g _: (ga, (g, Unit{}))
    case Fl.Val.con{+c, Fl.Val.u32{+u}} g _: (ga, (g, Unit{}))
    case Fl.Val.con{+c, Fl.Val.word{+n, +w}} g _: (ga, (g, Unit{}))
    case Fl.Val.con{+c, Fl.Val.odd{+k}} g _: (ga, (g, Unit{}))
    case Fl.Val.con{+c, Fl.Val.fun{+f, +ws}} g _: (ga, (g, Unit{}))
    case Fl.Val.con{+c, Fl.Val.exp{+f, +ws}} g _: (ga, (g, Unit{}))
    case Fl.Val.con{+c, Fl.Val.con{+d1, +d2}} g _: (ga, (g, Unit{}))

# FACT: its fields are good
def flds.good(x: Fl.Val, +good: Good(x), +cell: Is.cell(x)) -> Goods(Flds(x)):
  match x good cell:
    case Fl.Val.tup{+q, +a, +b} +g _:
      +ga = and.b(Fl.Val.is_term(a) && Fl.Val.is_term(b), Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.value{}), g)
      +gb = and.c(Fl.Val.is_term(a) && Fl.Val.is_term(b), Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.value{}), g)
      (ga, (gb, Unit{}))
    case Fl.Val.con{+a, +b} +g e:
      +ga = and.b(Fl.Val.is_term(a), Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.value{}), g)
      +gb = and.c(Fl.Val.is_term(a), Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.value{}), g)
      con.good(a, b, ga, gb, e)
    case Fl.Val.ctor{+k, Fl.Val.con{+a, +b}} g _:
      +vs = {Fl.Val.con{a, b} : Fl.Val}
      L.fst(Goods(List.of(vs)), Sames(List.of(vs)), ctor.fields(vs, K.and.r(Nat.is_lt(Fl.Val.length(vs), 16n), Re.Val.is_good(vs, Re.Place.fields{}), g)))
    case Fl.Val.lab{+k} _ e: K.ff(Goods(Flds(Fl.Val.lab{k})), e)
    case Fl.Val.rfl{} _ e: K.ff(Goods(Flds(Fl.Val.rfl{})), e)
    case Fl.Val.opq{} _ e: K.ff(Goods(Flds(Fl.Val.opq{})), e)
    case Fl.Val.nat{+n} _ e: K.ff(Goods(Flds(Fl.Val.nat{n})), e)
    case Fl.Val.u32{+u} _ e: K.ff(Goods(Flds(Fl.Val.u32{u})), e)
    case Fl.Val.word{+n, +w} _ e: K.ff(Goods(Flds(Fl.Val.word{n, w})), e)
    case Fl.Val.odd{+k} _ e: K.ff(Goods(Flds(Fl.Val.odd{k})), e)
    case Fl.Val.fun{+f, +ws} _ e: K.ff(Goods(Flds(Fl.Val.fun{f, ws})), e)
    case Fl.Val.exp{+f, +ws} _ e: K.ff(Goods(Flds(Fl.Val.exp{f, ws})), e)
    case Fl.Val.nil{} _ e: K.ff(Goods(Flds(Fl.Val.nil{})), e)
    case Fl.Val.ctor{+j, Fl.Val.lab{+k}} _ e: K.ff(Goods(Flds(Fl.Val.ctor{j, Fl.Val.lab{k}})), e)
    case Fl.Val.ctor{+j, Fl.Val.rfl{}} _ e: K.ff(Goods(Flds(Fl.Val.ctor{j, Fl.Val.rfl{}})), e)
    case Fl.Val.ctor{+j, Fl.Val.opq{}} _ e: K.ff(Goods(Flds(Fl.Val.ctor{j, Fl.Val.opq{}})), e)
    case Fl.Val.ctor{+j, Fl.Val.tup{+q, +x, +y}} _ e: K.ff(Goods(Flds(Fl.Val.ctor{j, Fl.Val.tup{q, x, y}})), e)
    case Fl.Val.ctor{+j, Fl.Val.ctor{+k, +ws}} _ e: K.ff(Goods(Flds(Fl.Val.ctor{j, Fl.Val.ctor{k, ws}})), e)
    case Fl.Val.ctor{+j, Fl.Val.nat{+n}} _ e: K.ff(Goods(Flds(Fl.Val.ctor{j, Fl.Val.nat{n}})), e)
    case Fl.Val.ctor{+j, Fl.Val.u32{+u}} _ e: K.ff(Goods(Flds(Fl.Val.ctor{j, Fl.Val.u32{u}})), e)
    case Fl.Val.ctor{+j, Fl.Val.word{+n, +w}} _ e: K.ff(Goods(Flds(Fl.Val.ctor{j, Fl.Val.word{n, w}})), e)
    case Fl.Val.ctor{+j, Fl.Val.odd{+k}} _ e: K.ff(Goods(Flds(Fl.Val.ctor{j, Fl.Val.odd{k}})), e)
    case Fl.Val.ctor{+j, Fl.Val.fun{+f, +ws}} _ e: K.ff(Goods(Flds(Fl.Val.ctor{j, Fl.Val.fun{f, ws}})), e)
    case Fl.Val.ctor{+j, Fl.Val.exp{+f, +ws}} _ e: K.ff(Goods(Flds(Fl.Val.ctor{j, Fl.Val.exp{f, ws}})), e)
    case Fl.Val.ctor{+j, Fl.Val.nil{}} _ e: K.ff(Goods(Flds(Fl.Val.ctor{j, Fl.Val.nil{}})), e)

# The stack of the law
# --------------------

def Push.all(fs: Vals(), g: Got()) -> Got():
  match fs:
    case Nil{}:
      g
    case Con{f, rest}:
      Push.all(rest, S.Item.push(B.Item.val{S.Val.sent(f)}, g))

def Stack.all(fs: Vals(), st: B.Stack()) -> B.Stack():
  match fs:
    case Nil{}:
      st
    case Con{f, rest}:
      Stack.all(rest, Con{B.Item.val{S.Val.sent(f)}, st})

def all.some(fs: Vals(), +st: B.Stack(), +r: B.Cells()) -> {Push.all(fs, Some{B.Got{st, r}}) == Some{B.Got{Stack.all(fs, st), r}} : Got()}:
  match fs:
    case Nil{}: {==}
    case Con{+f, +rest}: all.some(rest, Con{B.Item.val{S.Val.sent(f)}, st}, r)

def all.none(fs: Vals()) -> {Push.all(fs, None{}) == None{} : Got()}:
  match fs:
    case Nil{}: {==}
    case Con{_, +rest}: all.none(rest)

# the words after the fields of a list; is: its tail has a cell
def Row.con(is_cell: Bool) -> B.Cells():
  match is_cell:
    case True{}:
      [B.Cell{0, Bl.Tag.con()}]
    case False{}:
      [B.Cell{0, Bl.Tag.nil()}, B.Cell{0, Bl.Tag.con()}, B.Cell{0, Bl.Tag.con()}]

# what the word of a constructor k with n fields does
def Op.ctor(+k: Nm.Name(), n: Nat, g: Got()) -> Got():
  match g:
    case Some{B.Got{st, rest}}:
      B.Got.with(rest, vs => Some{Fl.Val.ctor{k, vs}}, B.Stack.take(n, st, False{}, Fl.Val.nil{}, Nil{}))
    case None{}:
      None{}

# what the own words of x do, after those of its fields
def Op(x: Fl.Val, +bn: B.Names, +kids: B.Vals(), g: Got()) -> Got():
  match x:
    case Fl.Val.tup{q, _, _}:
      Me.Push(bn, kids, B.Cell{0, Bl.Tag.pair(q)}, g)
    case Fl.Val.con{_, b}:
      Me.Runs(Row.con(Tail.is_cell(b)), bn, kids, g)
    case Fl.Val.ctor{k, vs}:
      Op.ctor(k, Len(List.of(vs)), g)
    case _:
      g

def Pushed(+x: Fl.Val, g: Got()) -> Got():
  S.Item.push(B.Item.val{S.Val.sent(x)}, g)

# a pair
def pair.two(q: Bk.Quan, +a: Fl.Val, +b: Fl.Val, +bn: B.Names, +kids: B.Vals(), g: Got()) -> {Me.Push(bn, kids, B.Cell{0, Bl.Tag.pair(q)}, S.Item.push(B.Item.val{b}, S.Item.push(B.Item.val{a}, g))) == S.Item.push(B.Item.val{Fl.Val.tup{q, a, b}}, g) : Got()}:
  match q g:
    case Bk.Quan.Q0{} Some{B.Got{_, _}}: {==}
    case Bk.Quan.Q1{} Some{B.Got{_, _}}: {==}
    case Bk.Quan.Q2{} Some{B.Got{_, _}}: {==}
    case Bk.Quan.Q0{} None{}: {==}
    case Bk.Quan.Q1{} None{}: {==}
    case Bk.Quan.Q2{} None{}: {==}

def op.tup(+q: Bk.Quan, +a: Fl.Val, +b: Fl.Val, +bn: B.Names, +kids: B.Vals(), +g: Got(), ha: Same(a), hb: Same(b)) -> {Me.Push(bn, kids, B.Cell{0, Bl.Tag.pair(q)}, Push.all([a, b], g)) == Pushed(Fl.Val.tup{q, a, b}, g) : Got()}:
  %Equal.sym(Fl.Val, S.Val.sent(a), a, ha) : {Me.Push(bn, kids, B.Cell{0, Bl.Tag.pair(q)}, S.Item.push(B.Item.val{S.Val.sent(b)}, S.Item.push(B.Item.val{_}, g))) == Pushed(Fl.Val.tup{q, a, b}, g) : Got()}
  %Equal.sym(Fl.Val, S.Val.sent(b), b, hb) : {Me.Push(bn, kids, B.Cell{0, Bl.Tag.pair(q)}, S.Item.push(B.Item.val{_}, S.Item.push(B.Item.val{a}, g))) == Pushed(Fl.Val.tup{q, a, b}, g) : Got()}
  pair.two(q, a, b, bn, kids, g)

# a list
def con.two(+a: Fl.Val, +b: Fl.Val, +bn: B.Names, +kids: B.Vals(), g: Got()) -> {Me.Push(bn, kids, B.Cell{0, Bl.Tag.con()}, S.Item.push(B.Item.val{b}, S.Item.push(B.Item.val{a}, g))) == S.Item.push(B.Item.val{Fl.Val.con{a, b}}, g) : Got()}:
  match g:
    case Some{B.Got{_, _}}: {==}
    case None{}: {==}

def con.last(+a: Fl.Val, +v: Fl.Val, +bn: B.Names, +kids: B.Vals(), g: Got()) -> {Me.Runs(Row.con(False{}), bn, kids, S.Item.push(B.Item.val{v}, S.Item.push(B.Item.val{a}, g))) == S.Item.push(B.Item.val{Fl.Val.con{a, Fl.Val.con{v, Fl.Val.nil{}}}}, g) : Got()}:
  match g:
    case Some{B.Got{_, _}}: {==}
    case None{}: {==}

def con.op(+a: Fl.Val, b: Fl.Val, +bn: B.Names, +kids: B.Vals(), +g: Got(), gb: Good(b), h: Is.cell(Fl.Val.con{a, b})) ->
  {Me.Runs(Row.con(Tail.is_cell(b)), bn, kids, S.Item.push(B.Item.val{S.Val.sent(Tail.val(b))}, S.Item.push(B.Item.val{a}, g))) == S.Item.push(B.Item.val{Fl.Val.con{a, S.Tail.sent(b)}}, g) : Got()}:
  match b gb h:
    case Fl.Val.lab{+k} _ _: con.last(a, Fl.Val.lab{k}, bn, kids, g)
    case Fl.Val.rfl{} _ _: con.last(a, Fl.Val.rfl{}, bn, kids, g)
    case Fl.Val.opq{} _ _: con.last(a, Fl.Val.opq{}, bn, kids, g)
    case Fl.Val.tup{+q, +x, +y} _ _: con.last(a, Fl.Val.tup{q, x, y}, bn, kids, g)
    case Fl.Val.ctor{+k, +ws} _ _: con.last(a, Fl.Val.ctor{k, ws}, bn, kids, g)
    case Fl.Val.nat{+n} _ _: con.last(a, Fl.Val.nat{n}, bn, kids, g)
    case Fl.Val.u32{+u} _ _: con.last(a, Fl.Val.u32{u}, bn, kids, g)
    case Fl.Val.word{+n, +w} _ _: con.last(a, Fl.Val.word{n, w}, bn, kids, g)
    case Fl.Val.odd{+k} _ _: con.last(a, Fl.Val.odd{k}, bn, kids, g)
    case Fl.Val.fun{+f, +ws} _ _: con.last(a, Fl.Val.fun{f, ws}, bn, kids, g)
    case Fl.Val.exp{+f, +ws} _ _: con.last(a, Fl.Val.exp{f, ws}, bn, kids, g)
    case Fl.Val.nil{} _ e: K.ff({Me.Runs(Row.con(Tail.is_cell(Fl.Val.nil{})), bn, kids, S.Item.push(B.Item.val{S.Val.sent(Tail.val(Fl.Val.nil{}))}, S.Item.push(B.Item.val{a}, g))) == S.Item.push(B.Item.val{Fl.Val.con{a, S.Tail.sent(Fl.Val.nil{})}}, g) : Got()}, e)
    case Fl.Val.con{+c, Fl.Val.nil{}} g0 _: 
      %Equal.sym(Fl.Val, S.Val.sent(c), c, term.same(c, and.a(Fl.Val.is_term(c), Re.Val.is_good(c, Re.Place.value{}), True{}, g0))) : {Me.Runs(Row.con(False{}), bn, kids, S.Item.push(B.Item.val{_}, S.Item.push(B.Item.val{a}, g))) == S.Item.push(B.Item.val{Fl.Val.con{a, Fl.Val.con{c, Fl.Val.nil{}}}}, g) : Got()}
      con.last(a, c, bn, kids, g)
    case Fl.Val.con{+c, Fl.Val.lab{+k}} _ _: con.two(a, S.Val.sent(Fl.Val.con{c, Fl.Val.lab{k}}), bn, kids, g)
    case Fl.Val.con{+c, Fl.Val.rfl{}} _ _: con.two(a, S.Val.sent(Fl.Val.con{c, Fl.Val.rfl{}}), bn, kids, g)
    case Fl.Val.con{+c, Fl.Val.opq{}} _ _: con.two(a, S.Val.sent(Fl.Val.con{c, Fl.Val.opq{}}), bn, kids, g)
    case Fl.Val.con{+c, Fl.Val.tup{+q, +x, +y}} _ _: con.two(a, S.Val.sent(Fl.Val.con{c, Fl.Val.tup{q, x, y}}), bn, kids, g)
    case Fl.Val.con{+c, Fl.Val.ctor{+k, +ws}} _ _: con.two(a, S.Val.sent(Fl.Val.con{c, Fl.Val.ctor{k, ws}}), bn, kids, g)
    case Fl.Val.con{+c, Fl.Val.nat{+n}} _ _: con.two(a, S.Val.sent(Fl.Val.con{c, Fl.Val.nat{n}}), bn, kids, g)
    case Fl.Val.con{+c, Fl.Val.u32{+u}} _ _: con.two(a, S.Val.sent(Fl.Val.con{c, Fl.Val.u32{u}}), bn, kids, g)
    case Fl.Val.con{+c, Fl.Val.word{+n, +w}} _ _: con.two(a, S.Val.sent(Fl.Val.con{c, Fl.Val.word{n, w}}), bn, kids, g)
    case Fl.Val.con{+c, Fl.Val.odd{+k}} _ _: con.two(a, S.Val.sent(Fl.Val.con{c, Fl.Val.odd{k}}), bn, kids, g)
    case Fl.Val.con{+c, Fl.Val.fun{+f, +ws}} _ _: con.two(a, S.Val.sent(Fl.Val.con{c, Fl.Val.fun{f, ws}}), bn, kids, g)
    case Fl.Val.con{+c, Fl.Val.exp{+f, +ws}} _ _: con.two(a, S.Val.sent(Fl.Val.con{c, Fl.Val.exp{f, ws}}), bn, kids, g)
    case Fl.Val.con{+c, Fl.Val.con{+d1, +d2}} _ _: con.two(a, S.Val.sent(Fl.Val.con{c, Fl.Val.con{d1, d2}}), bn, kids, g)

def con.sent(+a: Fl.Val, b: Fl.Val, h: Is.cell(Fl.Val.con{a, b})) -> {S.Val.sent(Fl.Val.con{a, b}) == Fl.Val.con{a, S.Tail.sent(b)} : Fl.Val}:
  match b h:
    case Fl.Val.lab{+k} _: {==}
    case Fl.Val.rfl{} _: {==}
    case Fl.Val.opq{} _: {==}
    case Fl.Val.tup{+q, +x, +y} _: {==}
    case Fl.Val.ctor{+k, +ws} _: {==}
    case Fl.Val.nat{+n} _: {==}
    case Fl.Val.u32{+u} _: {==}
    case Fl.Val.word{+n, +w} _: {==}
    case Fl.Val.odd{+k} _: {==}
    case Fl.Val.fun{+f, +ws} _: {==}
    case Fl.Val.exp{+f, +ws} _: {==}
    case Fl.Val.con{_, _} _: {==}
    case Fl.Val.nil{} e: K.ff({S.Val.sent(Fl.Val.con{a, Fl.Val.nil{}}) == Fl.Val.con{a, S.Tail.sent(Fl.Val.nil{})} : Fl.Val}, e)

# a constructor
def Vals.app(vs: Fl.Val, acc: Fl.Val) -> Fl.Val:
  match vs:
    case Fl.Val.con{a, b}:
      Fl.Val.con{a, Vals.app(b, acc)}
    case _:
      acc

def take.all(vs: Fl.Val, +m: Nat, +st: B.Stack(), +acc: Fl.Val, h: Sames(List.of(vs))) ->
  {B.Stack.take(Nat.add(Len(List.of(vs)), m), Stack.all(List.of(vs), st), False{}, acc, Nil{}) == B.Stack.take(m, st, False{}, Vals.app(vs, acc), Nil{}) : Maybe<&2, B.Took>}:
  match vs h:
    case Fl.Val.lab{k} _: {==}
    case Fl.Val.rfl{} _: {==}
    case Fl.Val.opq{} _: {==}
    case Fl.Val.tup{q, x, y} _: {==}
    case Fl.Val.ctor{k, ws} _: {==}
    case Fl.Val.nat{n} _: {==}
    case Fl.Val.u32{u} _: {==}
    case Fl.Val.word{n, w} _: {==}
    case Fl.Val.odd{k} _: {==}
    case Fl.Val.fun{f, ws} _: {==}
    case Fl.Val.exp{f, ws} _: {==}
    case Fl.Val.nil{} _: {==}
    case Fl.Val.con{+a, +b} Tuple{sa, sb}:
      +st1 = {Con{B.Item.val{S.Val.sent(a)}, st} : B.Stack()}
      %K.add.succ(Len(List.of(b)), m) : {B.Stack.take(_, Stack.all(List.of(b), st1), False{}, acc, Nil{}) == B.Stack.take(m, st, False{}, Fl.Val.con{a, Vals.app(b, acc)}, Nil{}) : Maybe<&2, B.Took>}
      Equal.trans(Maybe<&2, B.Took>, B.Stack.take(Nat.add(Len(List.of(b)), 1n+m), Stack.all(List.of(b), st1), False{}, acc, Nil{}), B.Stack.take(1n+m, st1, False{}, Vals.app(b, acc), Nil{}), B.Stack.take(m, st, False{}, Fl.Val.con{a, Vals.app(b, acc)}, Nil{}),
        take.all(b, 1n+m, st1, acc, sb),
        Equal.cong(Fl.Val, Maybe<&2, B.Took>, v => B.Stack.take(m, st, False{}, Fl.Val.con{v, Vals.app(b, acc)}, Nil{}), S.Val.sent(a), a, sa))

def app.nil(vs: Fl.Val, h: Fields.good(vs)) -> {Vals.app(vs, Fl.Val.nil{}) == vs : Fl.Val}:
  match vs h:
    case Fl.Val.lab{+k} e: K.ff({Vals.app(Fl.Val.lab{k}, Fl.Val.nil{}) == Fl.Val.lab{k} : Fl.Val}, e)
    case Fl.Val.rfl{} e: K.ff({Vals.app(Fl.Val.rfl{}, Fl.Val.nil{}) == Fl.Val.rfl{} : Fl.Val}, e)
    case Fl.Val.opq{} e: K.ff({Vals.app(Fl.Val.opq{}, Fl.Val.nil{}) == Fl.Val.opq{} : Fl.Val}, e)
    case Fl.Val.tup{+q, +x, +y} e: K.ff({Vals.app(Fl.Val.tup{q, x, y}, Fl.Val.nil{}) == Fl.Val.tup{q, x, y} : Fl.Val}, e)
    case Fl.Val.ctor{+k, +ws} e: K.ff({Vals.app(Fl.Val.ctor{k, ws}, Fl.Val.nil{}) == Fl.Val.ctor{k, ws} : Fl.Val}, e)
    case Fl.Val.nat{+n} e: K.ff({Vals.app(Fl.Val.nat{n}, Fl.Val.nil{}) == Fl.Val.nat{n} : Fl.Val}, e)
    case Fl.Val.u32{+u} e: K.ff({Vals.app(Fl.Val.u32{u}, Fl.Val.nil{}) == Fl.Val.u32{u} : Fl.Val}, e)
    case Fl.Val.word{+n, +w} e: K.ff({Vals.app(Fl.Val.word{n, w}, Fl.Val.nil{}) == Fl.Val.word{n, w} : Fl.Val}, e)
    case Fl.Val.odd{+k} e: K.ff({Vals.app(Fl.Val.odd{k}, Fl.Val.nil{}) == Fl.Val.odd{k} : Fl.Val}, e)
    case Fl.Val.fun{+f, +ws} e: K.ff({Vals.app(Fl.Val.fun{f, ws}, Fl.Val.nil{}) == Fl.Val.fun{f, ws} : Fl.Val}, e)
    case Fl.Val.exp{+f, +ws} e: K.ff({Vals.app(Fl.Val.exp{f, ws}, Fl.Val.nil{}) == Fl.Val.exp{f, ws} : Fl.Val}, e)
    case Fl.Val.nil{} _: {==}
    case Fl.Val.con{+a, +b} e:
      Equal.cong(Fl.Val, Fl.Val, v => Fl.Val.con{a, v}, Vals.app(b, Fl.Val.nil{}), b,
        app.nil(b, and.c(Fl.Val.is_term(a), Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.fields{}), e)))

def op.ctor(+k: Nm.Name(), +vs: Fl.Val, g: Got(), +h: Fields.good(vs)) -> {Op.ctor(k, Len(List.of(vs)), Push.all(List.of(vs), g)) == S.Item.push(B.Item.val{Fl.Val.ctor{k, vs}}, g) : Got()}:
  match g:
    case None{}:
      %Equal.sym(Got(), Push.all(List.of(vs), None{}), None{}, all.none(List.of(vs))) : {Op.ctor(k, Len(List.of(vs)), _) == None{} : Got()}
      {==}
    case Some{B.Got{+st, +r}}:
      +n = Len(List.of(vs))
      +mk = {v => Some{Fl.Val.ctor{k, v}} : Fl.Val -> Maybe<&2, Fl.Val>}
      %Equal.sym(Got(), Push.all(List.of(vs), Some{B.Got{st, r}}), Some{B.Got{Stack.all(List.of(vs), st), r}}, all.some(List.of(vs), st, r)) : {Op.ctor(k, n, _) == Some{B.Got{Con{B.Item.val{Fl.Val.ctor{k, vs}}, st}, r}} : Got()}
      %K.add.zero(n) : {B.Got.with(r, v => Some{Fl.Val.ctor{k, v}}, B.Stack.take(_, Stack.all(List.of(vs), st), False{}, Fl.Val.nil{}, Nil{})) == Some{B.Got{Con{B.Item.val{Fl.Val.ctor{k, vs}}, st}, r}} : Got()}
      +e = take.all(vs, 0n, st, Fl.Val.nil{}, L.snd(Goods(List.of(vs)), Sames(List.of(vs)), ctor.fields(vs, h)))
      %Equal.sym(Maybe<&2, B.Took>, B.Stack.take(Nat.add(n, 0n), Stack.all(List.of(vs), st), False{}, Fl.Val.nil{}, Nil{}), Some{B.Took{Vals.app(vs, Fl.Val.nil{}), Nil{}, st}}, e) :
        {B.Got.with(r, v => Some{Fl.Val.ctor{k, v}}, _) == Some{B.Got{Con{B.Item.val{Fl.Val.ctor{k, vs}}, st}, r}} : Got()}
      %Equal.sym(Fl.Val, Vals.app(vs, Fl.Val.nil{}), vs, app.nil(vs, h)) : {Some{B.Got{Con{B.Item.val{Fl.Val.ctor{k, _}}, st}, r}} == Some{B.Got{Con{B.Item.val{Fl.Val.ctor{k, vs}}, st}, r}} : Got()}
      {==}

# FACT: its own words, after those of its fields, mean it
def op.is(x: Fl.Val, +bn: B.Names, +kids: B.Vals(), +g: Got(), +good: Good(x), +cell: Is.cell(x)) -> {Op(x, bn, kids, Push.all(Flds(x), g)) == Pushed(x, g) : Got()}:
  match x good cell:
    case Fl.Val.tup{+q, +a, +b} +e _:
      op.tup(q, a, b, bn, kids, g, term.same(a, K.and.l(Fl.Val.is_term(a), Fl.Val.is_term(b), and.a(Fl.Val.is_term(a) && Fl.Val.is_term(b), Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.value{}), e))),
        term.same(b, K.and.r(Fl.Val.is_term(a), Fl.Val.is_term(b), and.a(Fl.Val.is_term(a) && Fl.Val.is_term(b), Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.value{}), e))))
    case Fl.Val.con{+a, +b} +e +c:
      +ta = and.a(Fl.Val.is_term(a), Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.value{}), e)
      +gb = and.c(Fl.Val.is_term(a), Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.value{}), e)
      %Equal.sym(Fl.Val, S.Val.sent(Fl.Val.con{a, b}), Fl.Val.con{a, S.Tail.sent(b)}, con.sent(a, b, c)) : {Op(Fl.Val.con{a, b}, bn, kids, Push.all([a, Tail.val(b)], g)) == S.Item.push(B.Item.val{_}, g) : Got()}
      %Equal.sym(Fl.Val, S.Val.sent(a), a, term.same(a, ta)) : {Me.Runs(Row.con(Tail.is_cell(b)), bn, kids, S.Item.push(B.Item.val{S.Val.sent(Tail.val(b))}, S.Item.push(B.Item.val{_}, g))) == S.Item.push(B.Item.val{Fl.Val.con{a, S.Tail.sent(b)}}, g) : Got()}
      con.op(a, b, bn, kids, g, gb, c)
    case Fl.Val.ctor{+k, Fl.Val.con{+a, +b}} e _:
      op.ctor(k, Fl.Val.con{a, b}, g, K.and.r(Nat.is_lt(Fl.Val.length(Fl.Val.con{a, b}), 16n), Re.Val.is_good(Fl.Val.con{a, b}, Re.Place.fields{}), e))
    case Fl.Val.lab{+k} _ e: K.ff({Op(Fl.Val.lab{k}, bn, kids, Push.all(Flds(Fl.Val.lab{k}), g)) == Pushed(Fl.Val.lab{k}, g) : Got()}, e)
    case Fl.Val.rfl{} _ e: K.ff({Op(Fl.Val.rfl{}, bn, kids, Push.all(Flds(Fl.Val.rfl{}), g)) == Pushed(Fl.Val.rfl{}, g) : Got()}, e)
    case Fl.Val.opq{} _ e: K.ff({Op(Fl.Val.opq{}, bn, kids, Push.all(Flds(Fl.Val.opq{}), g)) == Pushed(Fl.Val.opq{}, g) : Got()}, e)
    case Fl.Val.nat{+n} _ e: K.ff({Op(Fl.Val.nat{n}, bn, kids, Push.all(Flds(Fl.Val.nat{n}), g)) == Pushed(Fl.Val.nat{n}, g) : Got()}, e)
    case Fl.Val.u32{+u} _ e: K.ff({Op(Fl.Val.u32{u}, bn, kids, Push.all(Flds(Fl.Val.u32{u}), g)) == Pushed(Fl.Val.u32{u}, g) : Got()}, e)
    case Fl.Val.word{+n, +w} _ e: K.ff({Op(Fl.Val.word{n, w}, bn, kids, Push.all(Flds(Fl.Val.word{n, w}), g)) == Pushed(Fl.Val.word{n, w}, g) : Got()}, e)
    case Fl.Val.odd{+k} _ e: K.ff({Op(Fl.Val.odd{k}, bn, kids, Push.all(Flds(Fl.Val.odd{k}), g)) == Pushed(Fl.Val.odd{k}, g) : Got()}, e)
    case Fl.Val.fun{+f, +ws} _ e: K.ff({Op(Fl.Val.fun{f, ws}, bn, kids, Push.all(Flds(Fl.Val.fun{f, ws}), g)) == Pushed(Fl.Val.fun{f, ws}, g) : Got()}, e)
    case Fl.Val.exp{+f, +ws} _ e: K.ff({Op(Fl.Val.exp{f, ws}, bn, kids, Push.all(Flds(Fl.Val.exp{f, ws}), g)) == Pushed(Fl.Val.exp{f, ws}, g) : Got()}, e)
    case Fl.Val.nil{} _ e: K.ff({Op(Fl.Val.nil{}, bn, kids, Push.all(Flds(Fl.Val.nil{}), g)) == Pushed(Fl.Val.nil{}, g) : Got()}, e)
    case Fl.Val.ctor{+j, Fl.Val.lab{+k}} _ e: K.ff({Op(Fl.Val.ctor{j, Fl.Val.lab{k}}, bn, kids, Push.all(Flds(Fl.Val.ctor{j, Fl.Val.lab{k}}), g)) == Pushed(Fl.Val.ctor{j, Fl.Val.lab{k}}, g) : Got()}, e)
    case Fl.Val.ctor{+j, Fl.Val.rfl{}} _ e: K.ff({Op(Fl.Val.ctor{j, Fl.Val.rfl{}}, bn, kids, Push.all(Flds(Fl.Val.ctor{j, Fl.Val.rfl{}}), g)) == Pushed(Fl.Val.ctor{j, Fl.Val.rfl{}}, g) : Got()}, e)
    case Fl.Val.ctor{+j, Fl.Val.opq{}} _ e: K.ff({Op(Fl.Val.ctor{j, Fl.Val.opq{}}, bn, kids, Push.all(Flds(Fl.Val.ctor{j, Fl.Val.opq{}}), g)) == Pushed(Fl.Val.ctor{j, Fl.Val.opq{}}, g) : Got()}, e)
    case Fl.Val.ctor{+j, Fl.Val.tup{+q, +x, +y}} _ e: K.ff({Op(Fl.Val.ctor{j, Fl.Val.tup{q, x, y}}, bn, kids, Push.all(Flds(Fl.Val.ctor{j, Fl.Val.tup{q, x, y}}), g)) == Pushed(Fl.Val.ctor{j, Fl.Val.tup{q, x, y}}, g) : Got()}, e)
    case Fl.Val.ctor{+j, Fl.Val.ctor{+k, +ws}} _ e: K.ff({Op(Fl.Val.ctor{j, Fl.Val.ctor{k, ws}}, bn, kids, Push.all(Flds(Fl.Val.ctor{j, Fl.Val.ctor{k, ws}}), g)) == Pushed(Fl.Val.ctor{j, Fl.Val.ctor{k, ws}}, g) : Got()}, e)
    case Fl.Val.ctor{+j, Fl.Val.nat{+n}} _ e: K.ff({Op(Fl.Val.ctor{j, Fl.Val.nat{n}}, bn, kids, Push.all(Flds(Fl.Val.ctor{j, Fl.Val.nat{n}}), g)) == Pushed(Fl.Val.ctor{j, Fl.Val.nat{n}}, g) : Got()}, e)
    case Fl.Val.ctor{+j, Fl.Val.u32{+u}} _ e: K.ff({Op(Fl.Val.ctor{j, Fl.Val.u32{u}}, bn, kids, Push.all(Flds(Fl.Val.ctor{j, Fl.Val.u32{u}}), g)) == Pushed(Fl.Val.ctor{j, Fl.Val.u32{u}}, g) : Got()}, e)
    case Fl.Val.ctor{+j, Fl.Val.word{+n, +w}} _ e: K.ff({Op(Fl.Val.ctor{j, Fl.Val.word{n, w}}, bn, kids, Push.all(Flds(Fl.Val.ctor{j, Fl.Val.word{n, w}}), g)) == Pushed(Fl.Val.ctor{j, Fl.Val.word{n, w}}, g) : Got()}, e)
    case Fl.Val.ctor{+j, Fl.Val.odd{+k}} _ e: K.ff({Op(Fl.Val.ctor{j, Fl.Val.odd{k}}, bn, kids, Push.all(Flds(Fl.Val.ctor{j, Fl.Val.odd{k}}), g)) == Pushed(Fl.Val.ctor{j, Fl.Val.odd{k}}, g) : Got()}, e)
    case Fl.Val.ctor{+j, Fl.Val.fun{+f, +ws}} _ e: K.ff({Op(Fl.Val.ctor{j, Fl.Val.fun{f, ws}}, bn, kids, Push.all(Flds(Fl.Val.ctor{j, Fl.Val.fun{f, ws}}), g)) == Pushed(Fl.Val.ctor{j, Fl.Val.fun{f, ws}}, g) : Got()}, e)
    case Fl.Val.ctor{+j, Fl.Val.exp{+f, +ws}} _ e: K.ff({Op(Fl.Val.ctor{j, Fl.Val.exp{f, ws}}, bn, kids, Push.all(Flds(Fl.Val.ctor{j, Fl.Val.exp{f, ws}}), g)) == Pushed(Fl.Val.ctor{j, Fl.Val.exp{f, ws}}, g) : Got()}, e)
    case Fl.Val.ctor{+j, Fl.Val.nil{}} _ e: K.ff({Op(Fl.Val.ctor{j, Fl.Val.nil{}}, bn, kids, Push.all(Flds(Fl.Val.ctor{j, Fl.Val.nil{}}), g)) == Pushed(Fl.Val.ctor{j, Fl.Val.nil{}}, g) : Got()}, e)
