# selection: the cases of a constructor
# =====================================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Program/impl.bend as Pg
import ../../Prims/proofs/kit.bend as Nm
import ../../shared/wasm/kit.bend as K
import ../../Names/impl.bend as Na
import ../../Names/proof.bend as Np
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/arr_hold.bend as Ah
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_run.bend as Sr
import ./sim_val.bend as Sv
import ./sim_good.bend as Sg
import ./sim_env.bend as Se
import ./sim_pt.bend as Sp
import ./sim_end.bend as Sn
import ./sim_test.bend as St
import ./sim_make.bend as Mk
import ./sim_seen.bend as Sk
import ./sim_open.bend as Op
import ./valid_fun.bend as Vf

# A constructor that can be no array
# ----------------------------------

# the kind of flat array that the cell z can be
def Tree.kind(z: Gc.Tree) -> Sl.Tree:
  match z:
    case Gc.Tree.cell{Nt.Cell.ctor{k, n}, _, _}:
      Sl.Tree.of(k, n)
    case _:
      Sl.Tree.none{}

def Val.kind(v: Fl.Val) -> Sl.Tree:
  Tree.kind(Re.Tree.of(v))

def word.if(d: Bool, p: Sv.Ad, +w: Nt.Wd) -> {Sv.Ad.word(Sl.Tree.if(d, Sl.Tree.none{}), p, w) == w : Nt.Wd}:
  match d:
    case True{}:
      {==}
    case False{}:
      {==}

def word.none(t: Sl.Tree, d: Bool, p: Sv.Ad, +w: Nt.Wd, e: {t == Sl.Tree.none{} : Sl.Tree}) -> {Sv.Ad.word(Sl.Tree.if(d, t), p, w) == w : Nt.Wd}:
  %Equal.sym(Sl.Tree, t, Sl.Tree.none{}, e) : {Sv.Ad.word(Sl.Tree.if(d, _), p, w) == w : Nt.Wd}
  word.if(d, p, w)

def cell.kind(t: Nt.Cell, +d: Bool, +p: Sv.Ad, +zs: Gc.Tree, e: {Tree.kind(Gc.Tree.cell{t, d, zs}) == Sl.Tree.none{} : Sl.Tree}) -> {Sv.Cell.word(t, d, p) == Nt.Wd.ptr{t, d, Sv.Ad.a(p), False{}} : Nt.Wd}:
  match t:
    case Nt.Cell.ctor{+k, +n}:
      word.none(Sl.Tree.of(k, n), d, p, Nt.Wd.ptr{Nt.Cell.ctor{k, n}, d, Sv.Ad.a(p), False{}}, e)
    case Nt.Cell.pair{_}:
      {==}
    case Nt.Cell.con{}:
      {==}
    case Nt.Cell.fun{}:
      {==}
    case Nt.Cell.exp{}:
      {==}
    case Nt.Cell.frame{}:
      {==}

def tree.kind(z: Gc.Tree, +a: Sv.Ad, e: {Tree.kind(z) == Sl.Tree.none{} : Sl.Tree}) -> {Sv.Tree.word(z, a) == Sv.Tree.cell(z, Sv.Ad.a(a), False{}) : Nt.Wd}:
  match z:
    case Gc.Tree.leaf{_}:
      {==}
    case Gc.Tree.cell{+t, +d, +zs}:
      cell.kind(t, d, a, zs, e)
    case Gc.Tree.nil{}:
      {==}
    case Gc.Tree.con{_, _}:
      {==}

# its word is a cell
def val.cell(+v: Fl.Val, +a: Sv.Ad, no: {Val.kind(v) == Sl.Tree.none{} : Sl.Tree}) -> {Sv.Val.word(v, a) == Sv.Val.cell(v, Sv.Ad.a(a), False{}) : Nt.Wd}:
  tree.kind(Re.Tree.of(v), a, no)

def is.no(b: Bool, +t: Sl.Tree, some: {Sk.Is.none(t) == False{} : Bool}, e: {Sl.Tree.if(b, t) == Sl.Tree.none{} : Sl.Tree}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ft({True{} == False{} : Bool}, Equal.trans(Bool, True{}, Sk.Is.none(t), False{}, Equal.sym(Bool, Sk.Is.none(t), True{}, Equal.cong(Sl.Tree, Bool, t => Sk.Is.none(t), t, Sl.Tree.none{}, e)), some))
    case False{}:
      {==}

def no.name.two(a: Bool, b: Bool) -> {Bool.not(a && False{}) && Bool.not(b && False{}) == True{} : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def no.name.leaf(a: Bool, b: Bool, e: {a == False{} : Bool}) -> {Bool.not(a && True{}) && Bool.not(b && False{}) == True{} : Bool}:
  match a b:
    case True{} True{}:
      K.ft({Bool.not(True{} && True{}) && Bool.not(True{} && False{}) == True{} : Bool}, e)
    case True{} False{}:
      K.ft({Bool.not(True{} && True{}) && Bool.not(False{} && False{}) == True{} : Bool}, e)
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def no.name.node(a: Bool, b: Bool, e: {b == False{} : Bool}) -> {Bool.not(a && False{}) && Bool.not(b && True{}) == True{} : Bool}:
  match a b:
    case True{} True{}:
      K.ft({Bool.not(True{} && False{}) && Bool.not(True{} && True{}) == True{} : Bool}, e)
    case True{} False{}:
      {==}
    case False{} True{}:
      K.ft({Bool.not(False{} && False{}) && Bool.not(True{} && True{}) == True{} : Bool}, e)
    case False{} False{}:
      {==}

def solid.of(+k: List<&2, Word(8n)>, n: Nat, e: {Sl.Tree.of(k, n) == Sl.Tree.none{} : Sl.Tree}) -> {Ah.Cell.is_solid(Nt.Cell.ctor{k, n}) == True{} : Bool}:
  match n:
    case 0n:
      no.name.two(Na.Name.same(k, Sl.Name.leaf()), Na.Name.same(k, Sl.Name.node()))
    case 1n:
      no.name.leaf(Na.Name.same(k, Sl.Name.leaf()), Na.Name.same(k, Sl.Name.node()), is.no(Na.Name.same(k, Sl.Name.leaf()), Sl.Tree.leaf{}, {==}, e))
    case 2n:
      no.name.node(Na.Name.same(k, Sl.Name.leaf()), Na.Name.same(k, Sl.Name.node()), is.no(Na.Name.same(k, Sl.Name.node()), Sl.Tree.node{}, {==}, e))
    case 3n+_:
      no.name.two(Na.Name.same(k, Sl.Name.leaf()), Na.Name.same(k, Sl.Name.node()))

def kind.eq(+i: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +n: Nat, +r: Nat, ij: {i == j : List<&2, Word(8n)>}, nr: {n == r : Nat}, no: {Sl.Tree.of(j, r) == Sl.Tree.none{} : Sl.Tree}) -> {Sl.Tree.of(i, n) == Sl.Tree.none{} : Sl.Tree}:
  %Equal.sym(List<&2, Word(8n)>, i, j, ij) : {Sl.Tree.of(_, n) == Sl.Tree.none{} : Sl.Tree}
  %Equal.sym(Nat, n, r, nr) : {Sl.Tree.of(j, _) == Sl.Tree.none{} : Sl.Tree}
  no

# One field
# ---------

# the tree of the field i
def tree.at(vs: Fl.Val, i: Nat, +u: Fl.Val, at: {Fl.Val.at(vs, i) == Some{u} : Maybe<&2, Fl.Val>}) -> {Hp.Tree.at(Re.Val.tree(vs, True{}), i) == Some{Re.Tree.of(u)} : Maybe<&2, Gc.Tree>}:
  match vs i:
    case Fl.Val.con{+a1, _} 0n:
      Equal.cong(Fl.Val, Maybe<&2, Gc.Tree>, v => Some{Re.Tree.of(v)}, a1, u, K.some.inj(Fl.Val, a1, u, at))
    case Fl.Val.con{_, b1} 1n+j:
      tree.at(b1, j, u, at)
    case Fl.Val.lab{+k1} +i0:
      K.none.some(Fl.Val, {Hp.Tree.at(Re.Val.tree(Fl.Val.lab{k1}, True{}), i0) == Some{Re.Tree.of(u)} : Maybe<&2, Gc.Tree>}, u, at)
    case Fl.Val.rfl{} +i0:
      K.none.some(Fl.Val, {Hp.Tree.at(Re.Val.tree(Fl.Val.rfl{}, True{}), i0) == Some{Re.Tree.of(u)} : Maybe<&2, Gc.Tree>}, u, at)
    case Fl.Val.opq{} +i0:
      K.none.some(Fl.Val, {Hp.Tree.at(Re.Val.tree(Fl.Val.opq{}, True{}), i0) == Some{Re.Tree.of(u)} : Maybe<&2, Gc.Tree>}, u, at)
    case Fl.Val.tup{+q1, +a1, +b1} +i0:
      K.none.some(Fl.Val, {Hp.Tree.at(Re.Val.tree(Fl.Val.tup{q1, a1, b1}, True{}), i0) == Some{Re.Tree.of(u)} : Maybe<&2, Gc.Tree>}, u, at)
    case Fl.Val.ctor{+k1, +vs1} +i0:
      K.none.some(Fl.Val, {Hp.Tree.at(Re.Val.tree(Fl.Val.ctor{k1, vs1}, True{}), i0) == Some{Re.Tree.of(u)} : Maybe<&2, Gc.Tree>}, u, at)
    case Fl.Val.nat{+n1} +i0:
      K.none.some(Fl.Val, {Hp.Tree.at(Re.Val.tree(Fl.Val.nat{n1}, True{}), i0) == Some{Re.Tree.of(u)} : Maybe<&2, Gc.Tree>}, u, at)
    case Fl.Val.u32{+u1} +i0:
      K.none.some(Fl.Val, {Hp.Tree.at(Re.Val.tree(Fl.Val.u32{u1}, True{}), i0) == Some{Re.Tree.of(u)} : Maybe<&2, Gc.Tree>}, u, at)
    case Fl.Val.word{+n1, +w1} +i0:
      K.none.some(Fl.Val, {Hp.Tree.at(Re.Val.tree(Fl.Val.word{n1, w1}, True{}), i0) == Some{Re.Tree.of(u)} : Maybe<&2, Gc.Tree>}, u, at)
    case Fl.Val.odd{+k1} +i0:
      K.none.some(Fl.Val, {Hp.Tree.at(Re.Val.tree(Fl.Val.odd{k1}, True{}), i0) == Some{Re.Tree.of(u)} : Maybe<&2, Gc.Tree>}, u, at)
    case Fl.Val.fun{+f1, +vs1} +i0:
      K.none.some(Fl.Val, {Hp.Tree.at(Re.Val.tree(Fl.Val.fun{f1, vs1}, True{}), i0) == Some{Re.Tree.of(u)} : Maybe<&2, Gc.Tree>}, u, at)
    case Fl.Val.exp{+f1, +vs1} +i0:
      K.none.some(Fl.Val, {Hp.Tree.at(Re.Val.tree(Fl.Val.exp{f1, vs1}, True{}), i0) == Some{Re.Tree.of(u)} : Maybe<&2, Gc.Tree>}, u, at)
    case Fl.Val.nil{} +i0:
      K.none.some(Fl.Val, {Hp.Tree.at(Re.Val.tree(Fl.Val.nil{}, True{}), i0) == Some{Re.Tree.of(u)} : Maybe<&2, Gc.Tree>}, u, at)

def at.lt(vs: Fl.Val, i: Nat, +u: Fl.Val, at: {Fl.Val.at(vs, i) == Some{u} : Maybe<&2, Fl.Val>}) -> Ss.T(Nat.is_lt(i, Fl.Val.length(vs))):
  match vs i:
    case Fl.Val.con{_, _} 0n:
      {==}
    case Fl.Val.con{_, b1} 1n+j:
      at.lt(b1, j, u, at)
    case Fl.Val.lab{+k1} +i0:
      K.none.some(Fl.Val, Ss.T(Nat.is_lt(i0, Fl.Val.length(Fl.Val.lab{k1}))), u, at)
    case Fl.Val.rfl{} +i0:
      K.none.some(Fl.Val, Ss.T(Nat.is_lt(i0, Fl.Val.length(Fl.Val.rfl{}))), u, at)
    case Fl.Val.opq{} +i0:
      K.none.some(Fl.Val, Ss.T(Nat.is_lt(i0, Fl.Val.length(Fl.Val.opq{}))), u, at)
    case Fl.Val.tup{+q1, +a1, +b1} +i0:
      K.none.some(Fl.Val, Ss.T(Nat.is_lt(i0, Fl.Val.length(Fl.Val.tup{q1, a1, b1}))), u, at)
    case Fl.Val.ctor{+k1, +vs1} +i0:
      K.none.some(Fl.Val, Ss.T(Nat.is_lt(i0, Fl.Val.length(Fl.Val.ctor{k1, vs1}))), u, at)
    case Fl.Val.nat{+n1} +i0:
      K.none.some(Fl.Val, Ss.T(Nat.is_lt(i0, Fl.Val.length(Fl.Val.nat{n1}))), u, at)
    case Fl.Val.u32{+u1} +i0:
      K.none.some(Fl.Val, Ss.T(Nat.is_lt(i0, Fl.Val.length(Fl.Val.u32{u1}))), u, at)
    case Fl.Val.word{+n1, +w1} +i0:
      K.none.some(Fl.Val, Ss.T(Nat.is_lt(i0, Fl.Val.length(Fl.Val.word{n1, w1}))), u, at)
    case Fl.Val.odd{+k1} +i0:
      K.none.some(Fl.Val, Ss.T(Nat.is_lt(i0, Fl.Val.length(Fl.Val.odd{k1}))), u, at)
    case Fl.Val.fun{+f1, +vs1} +i0:
      K.none.some(Fl.Val, Ss.T(Nat.is_lt(i0, Fl.Val.length(Fl.Val.fun{f1, vs1}))), u, at)
    case Fl.Val.exp{+f1, +vs1} +i0:
      K.none.some(Fl.Val, Ss.T(Nat.is_lt(i0, Fl.Val.length(Fl.Val.exp{f1, vs1}))), u, at)
    case Fl.Val.nil{} +i0:
      K.none.some(Fl.Val, Ss.T(Nat.is_lt(i0, Fl.Val.length(Fl.Val.nil{}))), u, at)

# e, a constructor of the name j with the word w, gives its field i
def Field(+h: Ss.Here, +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +j: List<&2, Word(8n)>, +i: Nat, +u: Fl.Val) -> Data:
  Se.Evals(Nt.Exp.field{j, e, i}, Re.Tree.of(u), ls, h)

# the field i of the constructor w
def Field.of(h: Ss.Here, w: Nt.Wd, i: Nat) -> Maybe<&2, Nt.Wd>:
  match h:
    case Ss.Here{ms, _, +g0, _, _}:
      Nt.Exp.field.if(True{}, ms, Hp.Eng.pages(g0), w, i)

def field.run(h: Ss.Here, +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +j: List<&2, Word(8n)>, +i: Nat, +w: Nt.Wd, g: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, l: Ss.T(Nt.Label.is(Nt.Wd.label(w), j)), c: Ss.T(Nat.is_lt(i, Nt.Wd.count(w)))) ->
  {Nt.State.exp(Ss.Here.state(h), Nt.Exp.field{j, e, i}, ls) == Field.of(h, w, i) : Maybe<&2, Nt.Wd>}:
  match h:
    case Ss.Here{+ms, +r, +g0, +new, +old}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Hp.State.of(ms, r, g0), e, ls), Some{w}, g) : {Nt.Exp.field.run(ms, Hp.Eng.pages(g0), j, _, i) == Nt.Exp.field.if(True{}, ms, Hp.Eng.pages(g0), w, i) : Maybe<&2, Nt.Wd>}
      %Equal.sym(Bool, Nt.Label.is(Nt.Wd.label(w), j) && Nat.is_lt(i, Nt.Wd.count(w)), True{}, K.and.i(Nt.Label.is(Nt.Wd.label(w), j), Nat.is_lt(i, Nt.Wd.count(w)), l, c)) :
        {Nt.Exp.field.if(_, ms, Hp.Eng.pages(g0), w, i) == Nt.Exp.field.if(True{}, ms, Hp.Eng.pages(g0), w, i) : Maybe<&2, Nt.Wd>}
      {==}

# from a cell, it is a load
def field.load(h: Ss.Here, +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +i: Nat, +t: Nt.Cell, +d: Bool, +a: Nat, g: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{Nt.Wd.ptr{t, d, a, False{}}} : Maybe<&2, Nt.Wd>}) ->
  {Field.of(h, Nt.Wd.ptr{t, d, a, False{}}, i) == Nt.State.exp(Ss.Here.state(h), Nt.Exp.load{e, i}, ls) : Maybe<&2, Nt.Wd>}:
  match h:
    case Ss.Here{+ms, +r, +g0, +new, +old}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Hp.State.of(ms, r, g0), e, ls), Some{Nt.Wd.ptr{t, d, a, False{}}}, g) :
        {Field.of(Ss.Here{ms, r, g0, new, old}, Nt.Wd.ptr{t, d, a, False{}}, i) == Nt.Exp.load.run(ms, Hp.Eng.pages(g0), _, i) : Maybe<&2, Nt.Wd>}
      {==}

def View.fields(c: Maybe<&2, Fl.View>) -> Fl.Val:
  match c:
    case Some{Fl.View{_, vs}}:
      vs
    case None{}:
      Fl.Val.nil{}

# the fields of v as Flow sees them
def Val.fields(v: Fl.Val) -> Fl.Val:
  View.fields(Fl.Val.view(v))

def Is.cell(w: Nt.Wd) -> Bool:
  match w:
    case Nt.Wd.ptr{_, _, _, _}:
      True{}
    case _:
      False{}

def part.of(w: Nt.Wd, +ms: List<&2, Nt.Wd>, +pages: Nat, +i: Nat, +y: Nt.Wd, e: {Nt.Wd.part(w, i) == Some{y} : Maybe<&2, Nt.Wd>}, s: {Is.cell(w) == False{} : Bool}) -> {Nt.Exp.field.if(True{}, ms, pages, w, i) == Some{y} : Maybe<&2, Nt.Wd>}:
  match w:
    case Nt.Wd.ptr{+t1, +d1, +a1, +uw1759}:
      K.ft({Nt.Exp.field.if(True{}, ms, pages, Nt.Wd.ptr{t1, d1, a1, uw1759}, i) == Some{y} : Maybe<&2, Nt.Wd>}, s)
    case Nt.Wd.ctor{_}:
      e
    case Nt.Wd.odd{_}:
      e
    case Nt.Wd.lab{_}:
      e
    case Nt.Wd.rfl{}:
      e
    case Nt.Wd.opq{}:
      e
    case Nt.Wd.nil{}:
      e
    case Nt.Wd.nat{_}:
      e
    case Nt.Wd.word{_, _}:
      e
    case Nt.Wd.u32{_}:
      e
    case Nt.Wd.fun{_}:
      e
    case Nt.Wd.exp{_}:
      e
    case Nt.Wd.none{}:
      e
    case Nt.Wd.hdr{_, _}:
      e
    case Nt.Wd.fwd{_}:
      e
    case Nt.Wd.adr{_}:
      e
    case Nt.Wd.num{_}:
      e
    case Nt.Wd.slot{_, _}:
      e
    case Nt.Wd.raw{_}:
      e
    case Nt.Wd.arr{_, _, _, _}:
      e
    case Nt.Wd.flat{_, _}:
      e

def part.eq(h: Ss.Here, +w: Nt.Wd, +i: Nat, +y: Nt.Wd, e: {Nt.Wd.part(w, i) == Some{y} : Maybe<&2, Nt.Wd>}, s: {Is.cell(w) == False{} : Bool}) -> {Field.of(h, w, i) == Some{y} : Maybe<&2, Nt.Wd>}:
  match h:
    case Ss.Here{+ms, +r, +g0, +new, +old}:
      part.of(w, ms, Hp.Eng.pages(g0), i, y, e, s)

# a field of a number is a word with no cell
def part.has(+h: Ss.Here, +w: Nt.Wd, +i: Nat, +o: Fl.Val, +u: Fl.Val, e: {Nt.Wd.part(w, i) == Some{Sl.Wd.of(o)} : Maybe<&2, Nt.Wd>}, s: {Is.cell(w) == False{} : Bool}, flat: Ss.T(Fl.Val.is_flat(o)), q: {o == u : Fl.Val}) -> Hp.Ex(Nt.Wd, y => Gc.And({Field.of(h, w, i) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))):
  %q : Hp.Ex(Nt.Wd, y => Gc.And({Field.of(h, w, i) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(_), y)))
  (Sl.Wd.of(o), (part.eq(h, w, i, Sl.Wd.of(o), e, s), Sp.flat.holds(o, h, flat)))

def cell.has(+h: Ss.Here, +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +i: Nat, +t: Nt.Cell, +d: Bool, +a: Nat, +u: Fl.Val, +g: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{Nt.Wd.ptr{t, d, a, False{}}} : Maybe<&2, Nt.Wd>},
  r: Hp.Ex(Nt.Wd, y => Gc.And({Nt.State.exp(Ss.Here.state(h), Nt.Exp.load{e, i}, ls) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y)))) -> Hp.Ex(Nt.Wd, y => Gc.And({Field.of(h, Nt.Wd.ptr{t, d, a, False{}}, i) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))):
  match r:
    case Tuple{+y, Tuple{b, holds}}:
      (y, (Equal.trans(Maybe<&2, Nt.Wd>, Field.of(h, Nt.Wd.ptr{t, d, a, False{}}, i), Nt.State.exp(Ss.Here.state(h), Nt.Exp.load{e, i}, ls), Some{y}, field.load(h, ls, e, i, t, d, a, g), b), holds))

def bool.flat(b: Bool) -> Ss.T(Fl.Val.is_flat(Fl.Val.bool(b))):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# the field i of the value v, a constructor whose word e gives
def field.has(v: Fl.Val, i: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +a: Nat, +u: Fl.Val, +no: {Val.kind(v) == Sl.Tree.none{} : Sl.Tree}, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})),
  +g: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{Sv.Val.cell(v, a, False{})} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.cell(v, a, False{})), +at: {Fl.Val.at(Val.fields(v), i) == Some{u} : Maybe<&2, Fl.Val>}) ->
  Hp.Ex(Nt.Wd, y => Gc.And({Field.of(h, Sv.Val.cell(v, a, False{}), i) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))):
  match v i:
    case Fl.Val.ctor{+i1, Fl.Val.con{+a1, +b1}} +i0:
      cell.has(h, ls, e, i0, Nt.Cell.ctor{i1, 1n+Fl.Val.length(b1)}, Fl.Val.is_data(Fl.Val.ctor{i1, Fl.Val.con{a1, b1}}), a, u, g,
        Sh.load(x, fine, h, live, Nt.Cell.ctor{i1, 1n+Fl.Val.length(b1)}, solid.of(i1, 1n+Fl.Val.length(b1), no), Fl.Val.is_data(Fl.Val.ctor{i1, Fl.Val.con{a1, b1}}), Re.Val.tree(Fl.Val.con{a1, b1}, True{}), Sv.Val.cell(Fl.Val.ctor{i1, Fl.Val.con{a1, b1}}, a, False{}), holds, i0, Re.Tree.of(u), tree.at(Fl.Val.con{a1, b1}, i0, u, at), Sp.tree.value(u), e, ls, g))
    case Fl.Val.ctor{+i1, Fl.Val.lab{+k2}} +i0:
      K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Field.of(h, Sv.Val.cell(Fl.Val.ctor{i1, Fl.Val.lab{k2}}, a, False{}), i0) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.ctor{+i1, Fl.Val.rfl{}} +i0:
      K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Field.of(h, Sv.Val.cell(Fl.Val.ctor{i1, Fl.Val.rfl{}}, a, False{}), i0) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.ctor{+i1, Fl.Val.opq{}} +i0:
      K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Field.of(h, Sv.Val.cell(Fl.Val.ctor{i1, Fl.Val.opq{}}, a, False{}), i0) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.ctor{+i1, Fl.Val.tup{+q2, +a2, +b2}} +i0:
      K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Field.of(h, Sv.Val.cell(Fl.Val.ctor{i1, Fl.Val.tup{q2, a2, b2}}, a, False{}), i0) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.ctor{+i1, Fl.Val.ctor{+k2, +vs2}} +i0:
      K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Field.of(h, Sv.Val.cell(Fl.Val.ctor{i1, Fl.Val.ctor{k2, vs2}}, a, False{}), i0) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.ctor{+i1, Fl.Val.nat{+n2}} +i0:
      K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Field.of(h, Sv.Val.cell(Fl.Val.ctor{i1, Fl.Val.nat{n2}}, a, False{}), i0) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.ctor{+i1, Fl.Val.u32{+u2}} +i0:
      K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Field.of(h, Sv.Val.cell(Fl.Val.ctor{i1, Fl.Val.u32{u2}}, a, False{}), i0) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.ctor{+i1, Fl.Val.word{+n2, +w2}} +i0:
      K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Field.of(h, Sv.Val.cell(Fl.Val.ctor{i1, Fl.Val.word{n2, w2}}, a, False{}), i0) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.ctor{+i1, Fl.Val.odd{+k2}} +i0:
      K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Field.of(h, Sv.Val.cell(Fl.Val.ctor{i1, Fl.Val.odd{k2}}, a, False{}), i0) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.ctor{+i1, Fl.Val.fun{+f2, +vs2}} +i0:
      K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Field.of(h, Sv.Val.cell(Fl.Val.ctor{i1, Fl.Val.fun{f2, vs2}}, a, False{}), i0) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.ctor{+i1, Fl.Val.exp{+f2, +vs2}} +i0:
      K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Field.of(h, Sv.Val.cell(Fl.Val.ctor{i1, Fl.Val.exp{f2, vs2}}, a, False{}), i0) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.ctor{+i1, Fl.Val.nil{}} +i0:
      K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Field.of(h, Sv.Val.cell(Fl.Val.ctor{i1, Fl.Val.nil{}}, a, False{}), i0) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.nat{0n} +i0:
      K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Field.of(h, Sv.Val.cell(Fl.Val.nat{0n}, a, False{}), i0) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.nat{1n+(+n1)} 0n:
      part.has(h, Nt.Wd.nat{1n+n1}, 0n, Fl.Val.nat{n1}, u, {==}, {==}, Sg.fits.less(n1, 1n+n1, Sg.le.one(n1), good), K.some.inj(Fl.Val, Fl.Val.nat{n1}, u, at))
    case Fl.Val.nat{1n+(+n1)} 1n+(+i1):
      K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Field.of(h, Sv.Val.cell(Fl.Val.nat{1n+n1}, a, False{}), 1n+i1) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.u32{U32{+w1}} 0n:
      part.has(h, Nt.Wd.u32{w1}, 0n, Fl.Val.word{32n, w1}, u, {==}, {==}, {==}, K.some.inj(Fl.Val, Fl.Val.word{32n, w1}, u, at))
    case Fl.Val.u32{U32{+w1}} 1n+(+i1):
      K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Field.of(h, Sv.Val.cell(Fl.Val.u32{U32{w1}}, a, False{}), 1n+i1) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.word{0n, +w1} +i0:
      K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Field.of(h, Sv.Val.cell(Fl.Val.word{0n, w1}, a, False{}), i0) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.word{1n+(+n1), WCon{+c1, +w1}} 0n:
      part.has(h, Nt.Wd.word{1n+n1, WCon{c1, w1}}, 0n, Fl.Val.bool(c1), u, {==}, {==}, bool.flat(c1), K.some.inj(Fl.Val, Fl.Val.bool(c1), u, at))
    case Fl.Val.word{1n+(+n1), WCon{+c1, +w1}} 1n:
      part.has(h, Nt.Wd.word{1n+n1, WCon{c1, w1}}, 1n, Fl.Val.word{n1, w1}, u, {==}, {==}, Sg.le.pred(n1, 32n, good), K.some.inj(Fl.Val, Fl.Val.word{n1, w1}, u, at))
    case Fl.Val.word{1n+(+n1), WCon{+c1, +w1}} 2n+(+i1):
      K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Field.of(h, Sv.Val.cell(Fl.Val.word{1n+n1, WCon{c1, w1}}, a, False{}), 2n+i1) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.lab{+k1} +i0:
      K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Field.of(h, Sv.Val.cell(Fl.Val.lab{k1}, a, False{}), i0) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.rfl{} +i0:
      K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Field.of(h, Sv.Val.cell(Fl.Val.rfl{}, a, False{}), i0) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.opq{} +i0:
      K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Field.of(h, Sv.Val.cell(Fl.Val.opq{}, a, False{}), i0) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.tup{+q1, +a1, +b1} +i0:
      K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Field.of(h, Sv.Val.cell(Fl.Val.tup{q1, a1, b1}, a, False{}), i0) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.odd{+k1} +i0:
      K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Field.of(h, Sv.Val.cell(Fl.Val.odd{k1}, a, False{}), i0) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.fun{+f1, +vs1} +i0:
      K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Field.of(h, Sv.Val.cell(Fl.Val.fun{f1, vs1}, a, False{}), i0) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.exp{+f1, +vs1} +i0:
      K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Field.of(h, Sv.Val.cell(Fl.Val.exp{f1, vs1}, a, False{}), i0) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.nil{} +i0:
      K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Field.of(h, Sv.Val.cell(Fl.Val.nil{}, a, False{}), i0) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))), u, at)
    case Fl.Val.con{+a1, +b1} +i0:
      K.none.some(Fl.Val, Hp.Ex(Nt.Wd, y => Gc.And({Field.of(h, Sv.Val.cell(Fl.Val.con{a1, b1}, a, False{}), i0) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))), u, at)

def field.give(+h: Ss.Here, +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +j: List<&2, Word(8n)>, +i: Nat, +u: Fl.Val, +w: Nt.Wd, q: {Nt.State.exp(Ss.Here.state(h), Nt.Exp.field{j, e, i}, ls) == Field.of(h, w, i) : Maybe<&2, Nt.Wd>}, r: Hp.Ex(Nt.Wd, y => Gc.And({Field.of(h, w, i) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y)))) ->
  Field(h, ls, e, j, i, u):
  match r:
    case Tuple{+y, Tuple{b, holds}}:
      (y, (Equal.trans(Maybe<&2, Nt.Wd>, Nt.State.exp(Ss.Here.state(h), Nt.Exp.field{j, e, i}, ls), Field.of(h, w, i), Some{y}, q, b), holds))

def count.fields(c: Maybe<&2, Fl.View>) -> {Sv.View.count(c) == Fl.Val.length(View.fields(c)) : Nat}:
  match c:
    case Some{Fl.View{_, _}}:
      {==}
    case None{}:
      {==}

def field.at(+v: Fl.Val, +i: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +a: Nat, +j: List<&2, Word(8n)>, +u: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)),
  +no: {Val.kind(v) == Sl.Tree.none{} : Sl.Tree}, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +g: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{Sv.Val.cell(v, a, False{})} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.cell(v, a, False{})),
  label: Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(v)), j)), +at: {Fl.Val.at(Val.fields(v), i) == Some{u} : Maybe<&2, Fl.Val>}) -> Field(h, ls, e, j, i, u):
  +w = Sv.Val.cell(v, a, False{})
  field.give(h, ls, e, j, i, u, w,
    field.run(h, ls, e, j, i, w, g, (%Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Nt.Wd.label(w), Sv.View.label(Fl.Val.view(v)), Sv.word.label(v, a, False{}, term)) : Ss.T(Nt.Label.is(_, j)); label),
      (%Equal.sym(Nat, Nt.Wd.count(w), Sv.View.count(Fl.Val.view(v)), Sv.word.count(v, a, False{}, term)) : Ss.T(Nat.is_lt(i, _));
       %Equal.sym(Nat, Sv.View.count(Fl.Val.view(v)), Fl.Val.length(Val.fields(v)), count.fields(Fl.Val.view(v))) : Ss.T(Nat.is_lt(i, _)); at.lt(Val.fields(v), i, u, at))),
    field.has(v, i, x, fine, h, live, ls, e, a, u, no, good, g, holds, at))

# Lists of fields
# ---------------

def Val.rest(vs: Fl.Val) -> Fl.Val:
  match vs:
    case Fl.Val.con{_, b1}:
      b1
    case _:
      Fl.Val.nil{}

# the list vs without its first i values
def Val.drop(vs: Fl.Val, i: Nat) -> Fl.Val:
  match i:
    case 0n:
      vs
    case 1n+j:
      Val.rest(Val.drop(vs, j))

def Val.head(vs: Fl.Val) -> Maybe<&2, Fl.Val>:
  match vs:
    case Fl.Val.con{a1, _}:
      Some{a1}
    case _:
      None{}

def drop.con(i: Nat, +a1: Fl.Val, +b1: Fl.Val) -> {Val.drop(Fl.Val.con{a1, b1}, 1n+i) == Val.drop(b1, i) : Fl.Val}:
  match i:
    case 0n:
      {==}
    case 1n+(+j):
      Equal.cong(Fl.Val, Fl.Val, y => Val.rest(y), Val.drop(Fl.Val.con{a1, b1}, 1n+j), Val.drop(b1, j), drop.con(j, a1, b1))

def drop.nil(i: Nat, +vs: Fl.Val, e: {Val.rest(vs) == Fl.Val.nil{} : Fl.Val}) -> {Val.drop(vs, 1n+i) == Fl.Val.nil{} : Fl.Val}:
  match i:
    case 0n:
      e
    case 1n+(+j):
      %Equal.sym(Fl.Val, Val.drop(vs, 1n+j), Fl.Val.nil{}, drop.nil(j, vs, e)) : {Val.rest(_) == Fl.Val.nil{} : Fl.Val}
      {==}

# the value at i is the first one of what is left after i values
def at.drop(vs: Fl.Val, i: Nat) -> {Fl.Val.at(vs, i) == Val.head(Val.drop(vs, i)) : Maybe<&2, Fl.Val>}:
  match vs i:
    case Fl.Val.con{_, _} 0n:
      {==}
    case Fl.Val.con{+a1, +b1} 1n+(+j):
      %Equal.sym(Fl.Val, Val.drop(Fl.Val.con{a1, b1}, 1n+j), Val.drop(b1, j), drop.con(j, a1, b1)) : {Fl.Val.at(b1, j) == Val.head(_) : Maybe<&2, Fl.Val>}
      at.drop(b1, j)
    case Fl.Val.lab{+k1} 0n:
      {==}
    case Fl.Val.lab{+k1} 1n+(+j):
      %Equal.sym(Fl.Val, Val.drop(Fl.Val.lab{k1}, 1n+j), Fl.Val.nil{}, drop.nil(j, Fl.Val.lab{k1}, {==})) : {None{} == Val.head(_) : Maybe<&2, Fl.Val>}
      {==}
    case Fl.Val.rfl{} 0n:
      {==}
    case Fl.Val.rfl{} 1n+(+j):
      %Equal.sym(Fl.Val, Val.drop(Fl.Val.rfl{}, 1n+j), Fl.Val.nil{}, drop.nil(j, Fl.Val.rfl{}, {==})) : {None{} == Val.head(_) : Maybe<&2, Fl.Val>}
      {==}
    case Fl.Val.opq{} 0n:
      {==}
    case Fl.Val.opq{} 1n+(+j):
      %Equal.sym(Fl.Val, Val.drop(Fl.Val.opq{}, 1n+j), Fl.Val.nil{}, drop.nil(j, Fl.Val.opq{}, {==})) : {None{} == Val.head(_) : Maybe<&2, Fl.Val>}
      {==}
    case Fl.Val.tup{+q1, +a1, +b1} 0n:
      {==}
    case Fl.Val.tup{+q1, +a1, +b1} 1n+(+j):
      %Equal.sym(Fl.Val, Val.drop(Fl.Val.tup{q1, a1, b1}, 1n+j), Fl.Val.nil{}, drop.nil(j, Fl.Val.tup{q1, a1, b1}, {==})) : {None{} == Val.head(_) : Maybe<&2, Fl.Val>}
      {==}
    case Fl.Val.ctor{+k1, +vs1} 0n:
      {==}
    case Fl.Val.ctor{+k1, +vs1} 1n+(+j):
      %Equal.sym(Fl.Val, Val.drop(Fl.Val.ctor{k1, vs1}, 1n+j), Fl.Val.nil{}, drop.nil(j, Fl.Val.ctor{k1, vs1}, {==})) : {None{} == Val.head(_) : Maybe<&2, Fl.Val>}
      {==}
    case Fl.Val.nat{+n1} 0n:
      {==}
    case Fl.Val.nat{+n1} 1n+(+j):
      %Equal.sym(Fl.Val, Val.drop(Fl.Val.nat{n1}, 1n+j), Fl.Val.nil{}, drop.nil(j, Fl.Val.nat{n1}, {==})) : {None{} == Val.head(_) : Maybe<&2, Fl.Val>}
      {==}
    case Fl.Val.u32{+u1} 0n:
      {==}
    case Fl.Val.u32{+u1} 1n+(+j):
      %Equal.sym(Fl.Val, Val.drop(Fl.Val.u32{u1}, 1n+j), Fl.Val.nil{}, drop.nil(j, Fl.Val.u32{u1}, {==})) : {None{} == Val.head(_) : Maybe<&2, Fl.Val>}
      {==}
    case Fl.Val.word{+n1, +w1} 0n:
      {==}
    case Fl.Val.word{+n1, +w1} 1n+(+j):
      %Equal.sym(Fl.Val, Val.drop(Fl.Val.word{n1, w1}, 1n+j), Fl.Val.nil{}, drop.nil(j, Fl.Val.word{n1, w1}, {==})) : {None{} == Val.head(_) : Maybe<&2, Fl.Val>}
      {==}
    case Fl.Val.odd{+k1} 0n:
      {==}
    case Fl.Val.odd{+k1} 1n+(+j):
      %Equal.sym(Fl.Val, Val.drop(Fl.Val.odd{k1}, 1n+j), Fl.Val.nil{}, drop.nil(j, Fl.Val.odd{k1}, {==})) : {None{} == Val.head(_) : Maybe<&2, Fl.Val>}
      {==}
    case Fl.Val.fun{+f1, +vs1} 0n:
      {==}
    case Fl.Val.fun{+f1, +vs1} 1n+(+j):
      %Equal.sym(Fl.Val, Val.drop(Fl.Val.fun{f1, vs1}, 1n+j), Fl.Val.nil{}, drop.nil(j, Fl.Val.fun{f1, vs1}, {==})) : {None{} == Val.head(_) : Maybe<&2, Fl.Val>}
      {==}
    case Fl.Val.exp{+f1, +vs1} 0n:
      {==}
    case Fl.Val.exp{+f1, +vs1} 1n+(+j):
      %Equal.sym(Fl.Val, Val.drop(Fl.Val.exp{f1, vs1}, 1n+j), Fl.Val.nil{}, drop.nil(j, Fl.Val.exp{f1, vs1}, {==})) : {None{} == Val.head(_) : Maybe<&2, Fl.Val>}
      {==}
    case Fl.Val.nil{} 0n:
      {==}
    case Fl.Val.nil{} 1n+(+j):
      %Equal.sym(Fl.Val, Val.drop(Fl.Val.nil{}, 1n+j), Fl.Val.nil{}, drop.nil(j, Fl.Val.nil{}, {==})) : {None{} == Val.head(_) : Maybe<&2, Fl.Val>}
      {==}

def drop.at(+vs: Fl.Val, +i: Nat, +u: Fl.Val, +us: Fl.Val, e: {Val.drop(vs, i) == Fl.Val.con{u, us} : Fl.Val}) -> {Fl.Val.at(vs, i) == Some{u} : Maybe<&2, Fl.Val>}:
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.at(vs, i), Val.head(Val.drop(vs, i)), at.drop(vs, i)) : {_ == Some{u} : Maybe<&2, Fl.Val>}
  %Equal.sym(Fl.Val, Val.drop(vs, i), Fl.Val.con{u, us}, e) : {Val.head(_) == Some{u} : Maybe<&2, Fl.Val>}
  {==}

def drop.next(+vs: Fl.Val, +i: Nat, +u: Fl.Val, +us: Fl.Val, e: {Val.drop(vs, i) == Fl.Val.con{u, us} : Fl.Val}) -> {Val.drop(vs, 1n+i) == us : Fl.Val}:
  Equal.cong(Fl.Val, Fl.Val, y => Val.rest(y), Val.drop(vs, i), Fl.Val.con{u, us}, e)

# the values of an environment, then the list vs
# Fields from a cell
# ------------------

# each of the values us, which the cell in the local l has from the word i on, is a value of the environment
def loads.at(r: Nat, us: Fl.Val, +x: Ss.Fix, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +l: Nat, +i: Nat, +w: Nt.Wd, +t: Nt.Cell, +d1: Bool, +vs: Fl.Val, +g: {Nt.Wds.get(ls, l) == Some{w} : Maybe<&2, Nt.Wd>},
  +solid: {Ah.Cell.is_solid(t) == True{} : Bool}, +holds: Ss.Here.holds(h, Gc.Tree.cell{t, d1, Re.Val.tree(vs, True{})}, w), +drop: {Val.drop(vs, i) == us : Fl.Val}, len: {Fl.Val.length(us) == r : Nat}, +gu: Ss.T(Re.Val.is_good(us, Re.Place.fields{})), +ge: Ss.T(Re.Val.is_good(e, Re.Place.held{}))) ->
  Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, i), env), k, m, ls, h, Fl.Val.append(e, us), fs}, room):
  match r us:
    case 0n Fl.Val.nil{}:
      %Equal.sym(Fl.Val, Fl.Val.append(e, Fl.Val.nil{}), e, Op.append.nil(e, ge)) : Sp.At(x, Sp.Pt{env, k, m, ls, h, _, fs}, room)
      at
    case 1n+(+r1) Fl.Val.con{+a1, +b1}:
      %Op.append.snoc(e, a1, b1) : Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(1n+r1, l, i), env), k, m, ls, h, _, fs}, room)
      loads.at(r1, b1, x, room, Sl.Env.snoc(env, Nt.Exp.load{Nt.Exp.loc{l}, i}), k, m, ls, h, Fl.Val.snoc(e, a1), fs,
        Sp.at.value(x, room, Sp.Pt{env, k, m, ls, h, e, fs}, at, Nt.Exp.load{Nt.Exp.loc{l}, i}, a1, (w, (t, (d1, (Re.Val.tree(vs, True{}), (g, (solid, (holds, tree.at(vs, i, a1, drop.at(vs, i, a1, b1, drop))))))))), K.and.r(Fl.Val.is_term(a1), Re.Val.is_good(a1, Re.Place.value{}), K.and.l(Fl.Val.is_term(a1) && Re.Val.is_good(a1, Re.Place.value{}), Re.Val.is_good(b1, Re.Place.fields{}), gu))),
        l, 1n+i, w, t, d1, vs, g, solid, holds, drop.next(vs, i, a1, b1, drop), K.succ.inj(Fl.Val.length(b1), r1, len), K.and.r(Fl.Val.is_term(a1) && Re.Val.is_good(a1, Re.Place.value{}), Re.Val.is_good(b1, Re.Place.fields{}), gu),
        Sp.good.snoc(e, a1, ge, K.and.r(Fl.Val.is_term(a1), Re.Val.is_good(a1, Re.Place.value{}), K.and.l(Fl.Val.is_term(a1) && Re.Val.is_good(a1, Re.Place.value{}), Re.Val.is_good(b1, Re.Place.fields{}), gu))))
    case 0n Fl.Val.con{+a1, +b1}:
      K.zero.succ(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(0n, l, i), env), k, m, ls, h, Fl.Val.append(e, Fl.Val.con{a1, b1}), fs}, room), Fl.Val.length(b1), Equal.sym(Nat, 1n+Fl.Val.length(b1), 0n, len))
    case 1n+(+r1) Fl.Val.nil{}:
      K.zero.succ(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(1n+r1, l, i), env), k, m, ls, h, Fl.Val.append(e, Fl.Val.nil{}), fs}, room), r1, len)
    case 0n Fl.Val.lab{+k1}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(0n, l, i), env), k, m, ls, h, Fl.Val.append(e, Fl.Val.lab{k1}), fs}, room), gu)
    case 0n Fl.Val.rfl{}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(0n, l, i), env), k, m, ls, h, Fl.Val.append(e, Fl.Val.rfl{}), fs}, room), gu)
    case 0n Fl.Val.opq{}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(0n, l, i), env), k, m, ls, h, Fl.Val.append(e, Fl.Val.opq{}), fs}, room), gu)
    case 0n Fl.Val.tup{+q1, +a1, +b1}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(0n, l, i), env), k, m, ls, h, Fl.Val.append(e, Fl.Val.tup{q1, a1, b1}), fs}, room), gu)
    case 0n Fl.Val.ctor{+k1, +vs1}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(0n, l, i), env), k, m, ls, h, Fl.Val.append(e, Fl.Val.ctor{k1, vs1}), fs}, room), gu)
    case 0n Fl.Val.nat{+n1}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(0n, l, i), env), k, m, ls, h, Fl.Val.append(e, Fl.Val.nat{n1}), fs}, room), gu)
    case 0n Fl.Val.u32{+u1}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(0n, l, i), env), k, m, ls, h, Fl.Val.append(e, Fl.Val.u32{u1}), fs}, room), gu)
    case 0n Fl.Val.word{+n1, +w1}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(0n, l, i), env), k, m, ls, h, Fl.Val.append(e, Fl.Val.word{n1, w1}), fs}, room), gu)
    case 0n Fl.Val.odd{+k1}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(0n, l, i), env), k, m, ls, h, Fl.Val.append(e, Fl.Val.odd{k1}), fs}, room), gu)
    case 0n Fl.Val.fun{+f1, +vs1}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(0n, l, i), env), k, m, ls, h, Fl.Val.append(e, Fl.Val.fun{f1, vs1}), fs}, room), gu)
    case 0n Fl.Val.exp{+f1, +vs1}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(0n, l, i), env), k, m, ls, h, Fl.Val.append(e, Fl.Val.exp{f1, vs1}), fs}, room), gu)
    case 1n+(+r1) Fl.Val.lab{+k1}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(1n+r1, l, i), env), k, m, ls, h, Fl.Val.append(e, Fl.Val.lab{k1}), fs}, room), gu)
    case 1n+(+r1) Fl.Val.rfl{}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(1n+r1, l, i), env), k, m, ls, h, Fl.Val.append(e, Fl.Val.rfl{}), fs}, room), gu)
    case 1n+(+r1) Fl.Val.opq{}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(1n+r1, l, i), env), k, m, ls, h, Fl.Val.append(e, Fl.Val.opq{}), fs}, room), gu)
    case 1n+(+r1) Fl.Val.tup{+q1, +a1, +b1}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(1n+r1, l, i), env), k, m, ls, h, Fl.Val.append(e, Fl.Val.tup{q1, a1, b1}), fs}, room), gu)
    case 1n+(+r1) Fl.Val.ctor{+k1, +vs1}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(1n+r1, l, i), env), k, m, ls, h, Fl.Val.append(e, Fl.Val.ctor{k1, vs1}), fs}, room), gu)
    case 1n+(+r1) Fl.Val.nat{+n1}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(1n+r1, l, i), env), k, m, ls, h, Fl.Val.append(e, Fl.Val.nat{n1}), fs}, room), gu)
    case 1n+(+r1) Fl.Val.u32{+u1}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(1n+r1, l, i), env), k, m, ls, h, Fl.Val.append(e, Fl.Val.u32{u1}), fs}, room), gu)
    case 1n+(+r1) Fl.Val.word{+n1, +w1}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(1n+r1, l, i), env), k, m, ls, h, Fl.Val.append(e, Fl.Val.word{n1, w1}), fs}, room), gu)
    case 1n+(+r1) Fl.Val.odd{+k1}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(1n+r1, l, i), env), k, m, ls, h, Fl.Val.append(e, Fl.Val.odd{k1}), fs}, room), gu)
    case 1n+(+r1) Fl.Val.fun{+f1, +vs1}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(1n+r1, l, i), env), k, m, ls, h, Fl.Val.append(e, Fl.Val.fun{f1, vs1}), fs}, room), gu)
    case 1n+(+r1) Fl.Val.exp{+f1, +vs1}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(1n+r1, l, i), env), k, m, ls, h, Fl.Val.append(e, Fl.Val.exp{f1, vs1}), fs}, room), gu)

# Fields in locals
# ----------------

def field.by(+v: Fl.Val, +i: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +j: List<&2, Word(8n)>, +u: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +no: {Val.kind(v) == Sl.Tree.none{} : Sl.Tree}, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})),
  +label: Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(v)), j)), +at: {Fl.Val.at(Val.fields(v), i) == Some{u} : Maybe<&2, Fl.Val>}, r: Hp.Ex(Sv.Ad, a => St.Has(h, ls, e, v, a))) -> Field(h, ls, e, j, i, u):
  match r:
    case Tuple{+a, Tuple{g, holds}}:
      field.at(v, i, x, fine, h, live, ls, e, Sv.Ad.a(a), j, u, term, no, good, (%val.cell(v, a, no) : {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{_} : Maybe<&2, Nt.Wd>}; g), (%val.cell(v, a, no) : Ss.Here.holds(h, Re.Tree.of(v), _); holds), label, at)

# the word of e, by what e holds
def field.of(+v: Fl.Val, +i: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +j: List<&2, Word(8n)>, +u: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +no: {Val.kind(v) == Sl.Tree.none{} : Sl.Tree}, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})),
  holds: Se.Exp.holds(e, Re.Tree.of(v), ls, h), +label: Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(v)), j)), +at: {Fl.Val.at(Val.fields(v), i) == Some{u} : Maybe<&2, Fl.Val>}) -> Field(h, ls, e, j, i, u):
  field.by(v, i, x, fine, h, live, ls, e, j, u, term, no, good, label, at, St.has.of(h, ls, e, v, Se.exp.eval(e, x, fine, h, live, Re.Tree.of(v), Sp.tree.value(v), ls, holds)))

# the code goes on with the value v of the expression e in a new local
def let.sim(+x: Ss.Fix, +n: Nat, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +live: Ss.Here.live(x, h), +z: Nt.Exp, +v: Fl.Val, good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +y: Nt.Ins, +t: Fl.Step, r: Se.Evals(z, Re.Tree.of(v), ls, h),
  ih: @+w: Nt.Wd -> Sp.At(x, Sp.Pt{Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m, Nt.Wds.snoc(ls, w), h, Fl.Val.snoc(e, v), fs}, room) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, t, Nt.Ins.run(n, y, Nt.Wds.snoc(ls, w), Ss.Here.state(h), Ss.Fix.fs(x)))) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, t, Nt.Ins.run(n, Nt.Ins.let{z, y}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match r:
    case Tuple{+w, Tuple{g, holds}}:
      St.ends.same(x, Sn.Code.steps(x), 1n, n, t, Nt.Ins.run(n, Nt.Ins.let{z, y}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, y, Nt.Wds.snoc(ls, w), Ss.Here.state(h), Ss.Fix.fs(x)), Sr.run.let(n, z, y, ls, Ss.Here.state(h), Ss.Fix.fs(x), w, g),
        ih(w, Sp.at.value(x, room, Sp.Pt.local(Sp.Pt{env, k, m, ls, h, e, fs}, w, h), Sp.at.local(x, 0n, room, Sp.Pt{env, k, m, ls, h, e, fs}, at, w, h, live, Sh.after.refl(h)), Nt.Exp.loc{m}, v, Sp.at.last(x, room, Sp.Pt{env, k, m, ls, h, e, fs}, at, w, h, Re.Tree.of(v), holds), good)))

def lets.sim(r: Nat, us: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +c: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +live: Ss.Here.live(x, h), +ea: Nt.Exp, +v: Fl.Val, +i: Nat, +j: List<&2, Word(8n)>,
  +term: Ss.T(Fl.Val.is_term(v)), +no: {Val.kind(v) == Sl.Tree.none{} : Sl.Tree}, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +holds: Se.Exp.holds(ea, Re.Tree.of(v), ls, h), +label: Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(v)), j)), +drop: {Val.drop(Val.fields(v), i) == us : Fl.Val},
  len: {Fl.Val.length(us) == r : Nat}, +gu: Ss.T(Re.Val.is_good(us, Re.Place.fields{})), +ge: Ss.T(Re.Val.is_good(e, Re.Place.held{})), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, c, q)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, us), fs}}, Nt.Ins.run(n, Sl.Ins.fields(r, j, ea, i, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(r, m, Nil{}), env), k, Nat.add(r, m)))), ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match r us:
    case 0n Fl.Val.nil{}:
      %Equal.sym(Fl.Val, Fl.Val.append(e, Fl.Val.nil{}), e, Op.append.nil(e, ge)) : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, _, fs}}, Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(c, env, k, m)), ls, Ss.Here.state(h), Ss.Fix.fs(x)))
      ih(Sp.Pt{env, k, m, ls, h, e, fs}, at)
    case 1n+(+r1) Fl.Val.con{+a1, +b1}:
      %Op.append.snoc(e, a1, b1) : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, _, fs}}, Nt.Ins.run(n, Sl.Ins.fields(1n+r1, j, ea, i, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(1n+r1, m, Nil{}), env), k, Nat.add(1n+r1, m)))), ls, Ss.Here.state(h), Ss.Fix.fs(x)))
      %K.add.succ(r1, m) : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(Fl.Val.snoc(e, a1), b1), fs}}, Nt.Ins.run(n, Nt.Ins.let{Nt.Exp.field{j, ea, i}, Sl.Ins.fields(r1, j, ea, 1n+i, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(r1, 1n+m, Nil{}), Sl.Env.snoc(env, Nt.Exp.loc{m})), k, _)))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)))
      let.sim(x, n, room, env, k, m, ls, h, e, fs, at, live, Nt.Exp.field{j, ea, i}, a1, K.and.r(Fl.Val.is_term(a1), Re.Val.is_good(a1, Re.Place.value{}), K.and.l(Fl.Val.is_term(a1) && Re.Val.is_good(a1, Re.Place.value{}), Re.Val.is_good(b1, Re.Place.fields{}), gu)), Sl.Ins.fields(r1, j, ea, 1n+i, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(r1, 1n+m, Nil{}), Sl.Env.snoc(env, Nt.Exp.loc{m})), k, Nat.add(r1, 1n+m)))), Fl.Step.next{Fl.State{c, Fl.Val.append(Fl.Val.snoc(e, a1), b1), fs}},
        field.of(v, i, x, fine, h, live, ls, ea, j, a1, term, no, good, holds, label, drop.at(Val.fields(v), i, a1, b1, drop)),
        +w => at2 => lets.sim(r1, b1, x, fine, n, c, room, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m, Nt.Wds.snoc(ls, w), h, Fl.Val.snoc(e, a1), fs, at2, live, ea, v, 1n+i, j, term, no, good,
          Se.exp.next(ea, Re.Tree.of(v), ls, h, h, 0n, Sh.after.refl(h), w, holds), label, drop.next(Val.fields(v), i, a1, b1, drop), K.succ.inj(Fl.Val.length(b1), r1, len),
          K.and.r(Fl.Val.is_term(a1) && Re.Val.is_good(a1, Re.Place.value{}), Re.Val.is_good(b1, Re.Place.fields{}), gu), Sp.good.snoc(e, a1, ge, K.and.r(Fl.Val.is_term(a1), Re.Val.is_good(a1, Re.Place.value{}), K.and.l(Fl.Val.is_term(a1) && Re.Val.is_good(a1, Re.Place.value{}), Re.Val.is_good(b1, Re.Place.fields{}), gu))), ih))
    case 0n Fl.Val.con{+a1, +b1}:
      K.zero.succ(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, Fl.Val.con{a1, b1}), fs}}, Nt.Ins.run(n, Sl.Ins.fields(0n, j, ea, i, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(0n, m, Nil{}), env), k, Nat.add(0n, m)))), ls, Ss.Here.state(h), Ss.Fix.fs(x))), Fl.Val.length(b1), Equal.sym(Nat, 1n+Fl.Val.length(b1), 0n, len))
    case 1n+(+r1) Fl.Val.nil{}:
      K.zero.succ(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, Fl.Val.nil{}), fs}}, Nt.Ins.run(n, Sl.Ins.fields(1n+r1, j, ea, i, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(1n+r1, m, Nil{}), env), k, Nat.add(1n+r1, m)))), ls, Ss.Here.state(h), Ss.Fix.fs(x))), r1, len)
    case 0n Fl.Val.lab{+k1}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, Fl.Val.lab{k1}), fs}}, Nt.Ins.run(n, Sl.Ins.fields(0n, j, ea, i, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(0n, m, Nil{}), env), k, Nat.add(0n, m)))), ls, Ss.Here.state(h), Ss.Fix.fs(x))), gu)
    case 0n Fl.Val.rfl{}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, Fl.Val.rfl{}), fs}}, Nt.Ins.run(n, Sl.Ins.fields(0n, j, ea, i, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(0n, m, Nil{}), env), k, Nat.add(0n, m)))), ls, Ss.Here.state(h), Ss.Fix.fs(x))), gu)
    case 0n Fl.Val.opq{}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, Fl.Val.opq{}), fs}}, Nt.Ins.run(n, Sl.Ins.fields(0n, j, ea, i, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(0n, m, Nil{}), env), k, Nat.add(0n, m)))), ls, Ss.Here.state(h), Ss.Fix.fs(x))), gu)
    case 0n Fl.Val.tup{+q1, +a1, +b1}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, Fl.Val.tup{q1, a1, b1}), fs}}, Nt.Ins.run(n, Sl.Ins.fields(0n, j, ea, i, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(0n, m, Nil{}), env), k, Nat.add(0n, m)))), ls, Ss.Here.state(h), Ss.Fix.fs(x))), gu)
    case 0n Fl.Val.ctor{+k1, +vs1}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, Fl.Val.ctor{k1, vs1}), fs}}, Nt.Ins.run(n, Sl.Ins.fields(0n, j, ea, i, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(0n, m, Nil{}), env), k, Nat.add(0n, m)))), ls, Ss.Here.state(h), Ss.Fix.fs(x))), gu)
    case 0n Fl.Val.nat{+n1}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, Fl.Val.nat{n1}), fs}}, Nt.Ins.run(n, Sl.Ins.fields(0n, j, ea, i, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(0n, m, Nil{}), env), k, Nat.add(0n, m)))), ls, Ss.Here.state(h), Ss.Fix.fs(x))), gu)
    case 0n Fl.Val.u32{+u1}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, Fl.Val.u32{u1}), fs}}, Nt.Ins.run(n, Sl.Ins.fields(0n, j, ea, i, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(0n, m, Nil{}), env), k, Nat.add(0n, m)))), ls, Ss.Here.state(h), Ss.Fix.fs(x))), gu)
    case 0n Fl.Val.word{+n1, +w1}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, Fl.Val.word{n1, w1}), fs}}, Nt.Ins.run(n, Sl.Ins.fields(0n, j, ea, i, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(0n, m, Nil{}), env), k, Nat.add(0n, m)))), ls, Ss.Here.state(h), Ss.Fix.fs(x))), gu)
    case 0n Fl.Val.odd{+k1}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, Fl.Val.odd{k1}), fs}}, Nt.Ins.run(n, Sl.Ins.fields(0n, j, ea, i, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(0n, m, Nil{}), env), k, Nat.add(0n, m)))), ls, Ss.Here.state(h), Ss.Fix.fs(x))), gu)
    case 0n Fl.Val.fun{+f1, +vs1}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, Fl.Val.fun{f1, vs1}), fs}}, Nt.Ins.run(n, Sl.Ins.fields(0n, j, ea, i, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(0n, m, Nil{}), env), k, Nat.add(0n, m)))), ls, Ss.Here.state(h), Ss.Fix.fs(x))), gu)
    case 0n Fl.Val.exp{+f1, +vs1}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, Fl.Val.exp{f1, vs1}), fs}}, Nt.Ins.run(n, Sl.Ins.fields(0n, j, ea, i, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(0n, m, Nil{}), env), k, Nat.add(0n, m)))), ls, Ss.Here.state(h), Ss.Fix.fs(x))), gu)
    case 1n+(+r1) Fl.Val.lab{+k1}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, Fl.Val.lab{k1}), fs}}, Nt.Ins.run(n, Sl.Ins.fields(1n+r1, j, ea, i, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(1n+r1, m, Nil{}), env), k, Nat.add(1n+r1, m)))), ls, Ss.Here.state(h), Ss.Fix.fs(x))), gu)
    case 1n+(+r1) Fl.Val.rfl{}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, Fl.Val.rfl{}), fs}}, Nt.Ins.run(n, Sl.Ins.fields(1n+r1, j, ea, i, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(1n+r1, m, Nil{}), env), k, Nat.add(1n+r1, m)))), ls, Ss.Here.state(h), Ss.Fix.fs(x))), gu)
    case 1n+(+r1) Fl.Val.opq{}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, Fl.Val.opq{}), fs}}, Nt.Ins.run(n, Sl.Ins.fields(1n+r1, j, ea, i, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(1n+r1, m, Nil{}), env), k, Nat.add(1n+r1, m)))), ls, Ss.Here.state(h), Ss.Fix.fs(x))), gu)
    case 1n+(+r1) Fl.Val.tup{+q1, +a1, +b1}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, Fl.Val.tup{q1, a1, b1}), fs}}, Nt.Ins.run(n, Sl.Ins.fields(1n+r1, j, ea, i, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(1n+r1, m, Nil{}), env), k, Nat.add(1n+r1, m)))), ls, Ss.Here.state(h), Ss.Fix.fs(x))), gu)
    case 1n+(+r1) Fl.Val.ctor{+k1, +vs1}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, Fl.Val.ctor{k1, vs1}), fs}}, Nt.Ins.run(n, Sl.Ins.fields(1n+r1, j, ea, i, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(1n+r1, m, Nil{}), env), k, Nat.add(1n+r1, m)))), ls, Ss.Here.state(h), Ss.Fix.fs(x))), gu)
    case 1n+(+r1) Fl.Val.nat{+n1}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, Fl.Val.nat{n1}), fs}}, Nt.Ins.run(n, Sl.Ins.fields(1n+r1, j, ea, i, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(1n+r1, m, Nil{}), env), k, Nat.add(1n+r1, m)))), ls, Ss.Here.state(h), Ss.Fix.fs(x))), gu)
    case 1n+(+r1) Fl.Val.u32{+u1}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, Fl.Val.u32{u1}), fs}}, Nt.Ins.run(n, Sl.Ins.fields(1n+r1, j, ea, i, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(1n+r1, m, Nil{}), env), k, Nat.add(1n+r1, m)))), ls, Ss.Here.state(h), Ss.Fix.fs(x))), gu)
    case 1n+(+r1) Fl.Val.word{+n1, +w1}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, Fl.Val.word{n1, w1}), fs}}, Nt.Ins.run(n, Sl.Ins.fields(1n+r1, j, ea, i, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(1n+r1, m, Nil{}), env), k, Nat.add(1n+r1, m)))), ls, Ss.Here.state(h), Ss.Fix.fs(x))), gu)
    case 1n+(+r1) Fl.Val.odd{+k1}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, Fl.Val.odd{k1}), fs}}, Nt.Ins.run(n, Sl.Ins.fields(1n+r1, j, ea, i, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(1n+r1, m, Nil{}), env), k, Nat.add(1n+r1, m)))), ls, Ss.Here.state(h), Ss.Fix.fs(x))), gu)
    case 1n+(+r1) Fl.Val.fun{+f1, +vs1}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, Fl.Val.fun{f1, vs1}), fs}}, Nt.Ins.run(n, Sl.Ins.fields(1n+r1, j, ea, i, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(1n+r1, m, Nil{}), env), k, Nat.add(1n+r1, m)))), ls, Ss.Here.state(h), Ss.Fix.fs(x))), gu)
    case 1n+(+r1) Fl.Val.exp{+f1, +vs1}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, Fl.Val.exp{f1, vs1}), fs}}, Nt.Ins.run(n, Sl.Ins.fields(1n+r1, j, ea, i, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(1n+r1, m, Nil{}), env), k, Nat.add(1n+r1, m)))), ls, Ss.Here.state(h), Ss.Fix.fs(x))), gu)

# The case of a constructor
# -------------------------

def Is.load(s: Sl.Fields) -> Bool:
  match s:
    case Sl.Fields.load{}:
      True{}
    case Sl.Fields.let{}:
      False{}

# a constructor that can be a number has its fields in locals
def no.load(-g: Data, +i1: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, label: Ss.T(Sd.Name.is_eq(i1, j)), +es: {Sl.Fields.of(Nt.Special.of(j)) == Sl.Fields.load{} : Sl.Fields}, closed: {Is.load(Sl.Fields.of(Nt.Special.of(i1))) == False{} : Bool}) -> g:
  K.ff(g, (%closed : {_ == True{} : Bool}; %Equal.sym(List<&2, Word(8n)>, i1, j, Nm.name.eq(i1, j, label)) : {Is.load(Sl.Fields.of(Nt.Special.of(_))) == True{} : Bool};
    %Equal.sym(Sl.Fields, Sl.Fields.of(Nt.Special.of(j)), Sl.Fields.load{}, es) : {Is.load(_) == True{} : Bool}; {==}))

def loc.get(h: Ss.Here, +l: Nat, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, g: {Nt.State.exp(Ss.Here.state(h), Nt.Exp.loc{l}, ls) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Nt.Wds.get(ls, l) == Some{w} : Maybe<&2, Nt.Wd>}:
  match h:
    case Ss.Here{_, _, _, _, _}:
      g

def loads.none(r: Nat, +x: Ss.Fix, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +l: Nat, len: {0n == r : Nat}, ge: Ss.T(Re.Val.is_good(e, Re.Place.held{}))) ->
  Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), env), k, m, ls, h, Fl.Val.append(e, Fl.Val.nil{}), fs}, room):
  match r:
    case 0n:
      %Equal.sym(Fl.Val, Fl.Val.append(e, Fl.Val.nil{}), e, Op.append.nil(e, ge)) : Sp.At(x, Sp.Pt{env, k, m, ls, h, _, fs}, room)
      at
    case 1n+(+r1):
      K.zero.succ(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(1n+r1, l, 0n), env), k, m, ls, h, Fl.Val.append(e, Fl.Val.nil{}), fs}, room), r1, len)

# the fields of a cell in the local l
def arm.loads(v: Fl.Val, +x: Ss.Fix, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +r: Nat, +j: List<&2, Word(8n)>, +l: Nat, +a: Nat, +no: {Val.kind(v) == Sl.Tree.none{} : Sl.Tree}, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +g: {Nt.State.exp(Ss.Here.state(h), Nt.Exp.loc{l}, ls) == Some{Sv.Val.cell(v, a, False{})} : Maybe<&2, Nt.Wd>},
  +holds: Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.cell(v, a, False{})), +label: Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(v)), j)), len: {Fl.Val.length(Val.fields(v)) == r : Nat}, +ge: Ss.T(Re.Val.is_good(e, Re.Place.held{})),
  +es: {Sl.Fields.of(Nt.Special.of(j)) == Sl.Fields.load{} : Sl.Fields}) -> Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), env), k, m, ls, h, Fl.Val.append(e, Val.fields(v)), fs}, room):
  match v:
    case Fl.Val.ctor{+i1, Fl.Val.con{+a1, +b1}}:
      loads.at(r, Fl.Val.con{a1, b1}, x, room, env, k, m, ls, h, e, fs, at, l, 0n, Sv.Val.cell(Fl.Val.ctor{i1, Fl.Val.con{a1, b1}}, a, False{}), Nt.Cell.ctor{i1, 1n+Fl.Val.length(b1)}, Fl.Val.is_data(Fl.Val.ctor{i1, Fl.Val.con{a1, b1}}), Fl.Val.con{a1, b1},
        loc.get(h, l, ls, Sv.Val.cell(Fl.Val.ctor{i1, Fl.Val.con{a1, b1}}, a, False{}), g), solid.of(i1, 1n+Fl.Val.length(b1), no), holds, {==}, len, Sg.view.good(Fl.Val.ctor{i1, Fl.Val.con{a1, b1}}, good), ge)
    case Fl.Val.ctor{+i1, Fl.Val.nil{}}:
      loads.none(r, x, room, env, k, m, ls, h, e, fs, at, l, len, ge)
    case Fl.Val.ctor{+i1, Fl.Val.lab{+k2}}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), env), k, m, ls, h, Fl.Val.append(e, Val.fields(Fl.Val.ctor{i1, Fl.Val.lab{k2}})), fs}, room), good)
    case Fl.Val.ctor{+i1, Fl.Val.rfl{}}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), env), k, m, ls, h, Fl.Val.append(e, Val.fields(Fl.Val.ctor{i1, Fl.Val.rfl{}})), fs}, room), good)
    case Fl.Val.ctor{+i1, Fl.Val.opq{}}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), env), k, m, ls, h, Fl.Val.append(e, Val.fields(Fl.Val.ctor{i1, Fl.Val.opq{}})), fs}, room), good)
    case Fl.Val.ctor{+i1, Fl.Val.tup{+q2, +a2, +b2}}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), env), k, m, ls, h, Fl.Val.append(e, Val.fields(Fl.Val.ctor{i1, Fl.Val.tup{q2, a2, b2}})), fs}, room), good)
    case Fl.Val.ctor{+i1, Fl.Val.ctor{+k2, +vs2}}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), env), k, m, ls, h, Fl.Val.append(e, Val.fields(Fl.Val.ctor{i1, Fl.Val.ctor{k2, vs2}})), fs}, room), good)
    case Fl.Val.ctor{+i1, Fl.Val.nat{+n2}}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), env), k, m, ls, h, Fl.Val.append(e, Val.fields(Fl.Val.ctor{i1, Fl.Val.nat{n2}})), fs}, room), good)
    case Fl.Val.ctor{+i1, Fl.Val.u32{+u2}}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), env), k, m, ls, h, Fl.Val.append(e, Val.fields(Fl.Val.ctor{i1, Fl.Val.u32{u2}})), fs}, room), good)
    case Fl.Val.ctor{+i1, Fl.Val.word{+n2, +w2}}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), env), k, m, ls, h, Fl.Val.append(e, Val.fields(Fl.Val.ctor{i1, Fl.Val.word{n2, w2}})), fs}, room), good)
    case Fl.Val.ctor{+i1, Fl.Val.odd{+k2}}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), env), k, m, ls, h, Fl.Val.append(e, Val.fields(Fl.Val.ctor{i1, Fl.Val.odd{k2}})), fs}, room), good)
    case Fl.Val.ctor{+i1, Fl.Val.fun{+f2, +vs2}}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), env), k, m, ls, h, Fl.Val.append(e, Val.fields(Fl.Val.ctor{i1, Fl.Val.fun{f2, vs2}})), fs}, room), good)
    case Fl.Val.ctor{+i1, Fl.Val.exp{+f2, +vs2}}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), env), k, m, ls, h, Fl.Val.append(e, Val.fields(Fl.Val.ctor{i1, Fl.Val.exp{f2, vs2}})), fs}, room), good)
    case Fl.Val.nat{0n}:
      no.load(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), env), k, m, ls, h, Fl.Val.append(e, Val.fields(Fl.Val.nat{0n})), fs}, room), Nt.Name.zero(), j, label, es, {==})
    case Fl.Val.nat{1n+(+n1)}:
      no.load(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), env), k, m, ls, h, Fl.Val.append(e, Val.fields(Fl.Val.nat{1n+n1})), fs}, room), Nt.Name.succ(), j, label, es, {==})
    case Fl.Val.u32{U32{+w1}}:
      no.load(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), env), k, m, ls, h, Fl.Val.append(e, Val.fields(Fl.Val.u32{U32{w1}})), fs}, room), Nt.Name.u32(), j, label, es, {==})
    case Fl.Val.word{0n, +w1}:
      no.load(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), env), k, m, ls, h, Fl.Val.append(e, Val.fields(Fl.Val.word{0n, w1})), fs}, room), Pg.Program.name.wnil(), j, label, es, {==})
    case Fl.Val.word{1n+(+n1), WCon{+c1, +w1}}:
      no.load(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), env), k, m, ls, h, Fl.Val.append(e, Val.fields(Fl.Val.word{1n+n1, WCon{c1, w1}})), fs}, room), Pg.Program.name.wcon(), j, label, es, {==})
    case Fl.Val.lab{+k1}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), env), k, m, ls, h, Fl.Val.append(e, Val.fields(Fl.Val.lab{k1})), fs}, room), label)
    case Fl.Val.rfl{}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), env), k, m, ls, h, Fl.Val.append(e, Val.fields(Fl.Val.rfl{})), fs}, room), label)
    case Fl.Val.opq{}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), env), k, m, ls, h, Fl.Val.append(e, Val.fields(Fl.Val.opq{})), fs}, room), label)
    case Fl.Val.tup{+q1, +a1, +b1}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), env), k, m, ls, h, Fl.Val.append(e, Val.fields(Fl.Val.tup{q1, a1, b1})), fs}, room), label)
    case Fl.Val.odd{+k1}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), env), k, m, ls, h, Fl.Val.append(e, Val.fields(Fl.Val.odd{k1})), fs}, room), label)
    case Fl.Val.fun{+f1, +vs1}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), env), k, m, ls, h, Fl.Val.append(e, Val.fields(Fl.Val.fun{f1, vs1})), fs}, room), label)
    case Fl.Val.exp{+f1, +vs1}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), env), k, m, ls, h, Fl.Val.append(e, Val.fields(Fl.Val.exp{f1, vs1})), fs}, room), label)
    case Fl.Val.nil{}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), env), k, m, ls, h, Fl.Val.append(e, Val.fields(Fl.Val.nil{})), fs}, room), label)
    case Fl.Val.con{+a1, +b1}:
      K.ff(Sp.At(x, Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), env), k, m, ls, h, Fl.Val.append(e, Val.fields(Fl.Val.con{a1, b1})), fs}, room), label)

def fields.are(t: Maybe<&2, Fl.View>, h: Ss.T(Sg.Fields.good(t))) -> Ss.T(Re.Val.is_good(View.fields(t), Re.Place.fields{})):
  match t:
    case Some{Fl.View{_, _}}:
      h
    case None{}:
      {==}

# the fields in locals, one after the other
def arm.lets(+v: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +c: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +live: Ss.Here.live(x, h), +r: Nat, +j: List<&2, Word(8n)>, +ea: Nt.Exp, +term: Ss.T(Fl.Val.is_term(v)), +no: {Val.kind(v) == Sl.Tree.none{} : Sl.Tree}, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})),
  holds: Se.Exp.holds(ea, Re.Tree.of(v), ls, h), label: Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(v)), j)), len: {Fl.Val.length(Val.fields(v)) == r : Nat}, ge: Ss.T(Re.Val.is_good(e, Re.Place.held{})), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, c, q)) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, Val.fields(v)), fs}}, Nt.Ins.run(n, Sn.Gen.code(Sl.Gen.with(Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(r, m, Nil{}), env), k, Nat.add(r, m)), 0n, i => Sl.Ins.fields(r, j, ea, 0n, i))), ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  St.ends.with(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, Val.fields(v)), fs}}, Sl.Code.gen(c, Sl.Env.with(Sl.Exp.locs(r, m, Nil{}), env), k, Nat.add(r, m)), 0n, i => Sl.Ins.fields(r, j, ea, 0n, i), ls, Ss.Here.state(h), Ss.Fix.fs(x),
    lets.sim(r, Val.fields(v), x, fine, n, c, room, env, k, m, ls, h, e, fs, at, live, ea, v, 0n, j, term, no, good, holds, label, {==}, len, fields.are(Fl.Val.view(v), Sg.view.good(v, good)), ge, ih))

# The three kinds of case
# -----------------------

def fields.kind(us: Fl.Val, +i1: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +r: Nat, ij: {i1 == j : List<&2, Word(8n)>}, len: {Fl.Val.length(us) == r : Nat}, no: {Sl.Tree.of(j, r) == Sl.Tree.none{} : Sl.Tree}) -> {Val.kind(Fl.Val.ctor{i1, us}) == Sl.Tree.none{} : Sl.Tree}:
  match us:
    case Fl.Val.con{+a, +b}:
      kind.eq(i1, j, 1n+Fl.Val.length(b), r, ij, len, no)
    case Fl.Val.lab{+a}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{+a, +b, +c}:
      {==}
    case Fl.Val.ctor{+a, +b}:
      {==}
    case Fl.Val.nat{+a}:
      {==}
    case Fl.Val.u32{+a}:
      {==}
    case Fl.Val.word{+a, +b}:
      {==}
    case Fl.Val.odd{+a}:
      {==}
    case Fl.Val.fun{+a, +b}:
      {==}
    case Fl.Val.exp{+a, +b}:
      {==}
    case Fl.Val.nil{}:
      {==}

# a value of the name j with r fields is a cell when the case is of no array
def kind.none(v: Fl.Val, +j: List<&2, Word(8n)>, +r: Nat, label: Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(v)), j)), len: {Fl.Val.length(Val.fields(v)) == r : Nat}, no: {Sl.Tree.of(j, r) == Sl.Tree.none{} : Sl.Tree}) -> {Val.kind(v) == Sl.Tree.none{} : Sl.Tree}:
  match v:
    case Fl.Val.ctor{+i1, +us}:
      fields.kind(us, i1, j, r, Nm.name.eq(i1, j, label), len, no)
    case Fl.Val.lab{+a}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{+a, +b, +c}:
      K.ff({Val.kind(Fl.Val.tup{a, b, c}) == Sl.Tree.none{} : Sl.Tree}, label)
    case Fl.Val.nat{+a}:
      {==}
    case Fl.Val.u32{+a}:
      {==}
    case Fl.Val.word{+a, +b}:
      {==}
    case Fl.Val.odd{+a}:
      {==}
    case Fl.Val.fun{+a, +b}:
      K.ff({Val.kind(Fl.Val.fun{a, b}) == Sl.Tree.none{} : Sl.Tree}, label)
    case Fl.Val.exp{+a, +b}:
      K.ff({Val.kind(Fl.Val.exp{a, b}) == Sl.Tree.none{} : Sl.Tree}, label)
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+a, +b}:
      K.ff({Val.kind(Fl.Val.con{a, b}) == Sl.Tree.none{} : Sl.Tree}, label)

def is.leaf(v: Fl.Val, label: Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(v)), Sl.Name.leaf()))) -> Hp.Ex(Fl.Val, vs => {v == Fl.Val.ctor{Sl.Name.leaf(), vs} : Fl.Val}):
  match v:
    case Fl.Val.ctor{+i1, +us}:
      (us, Equal.cong(List<&2, Word(8n)>, Fl.Val, i => Fl.Val.ctor{i, us}, i1, Sl.Name.leaf(), Nm.name.eq(i1, Sl.Name.leaf(), label)))
    case Fl.Val.lab{+a}:
      K.ff(Hp.Ex(Fl.Val, vs => {Fl.Val.lab{a} == Fl.Val.ctor{Sl.Name.leaf(), vs} : Fl.Val}), label)
    case Fl.Val.rfl{}:
      K.ff(Hp.Ex(Fl.Val, vs => {Fl.Val.rfl{} == Fl.Val.ctor{Sl.Name.leaf(), vs} : Fl.Val}), label)
    case Fl.Val.opq{}:
      K.ff(Hp.Ex(Fl.Val, vs => {Fl.Val.opq{} == Fl.Val.ctor{Sl.Name.leaf(), vs} : Fl.Val}), label)
    case Fl.Val.tup{+a, +b, +c}:
      K.ff(Hp.Ex(Fl.Val, vs => {Fl.Val.tup{a, b, c} == Fl.Val.ctor{Sl.Name.leaf(), vs} : Fl.Val}), label)
    case Fl.Val.odd{+a}:
      K.ff(Hp.Ex(Fl.Val, vs => {Fl.Val.odd{a} == Fl.Val.ctor{Sl.Name.leaf(), vs} : Fl.Val}), label)
    case Fl.Val.fun{+a, +b}:
      K.ff(Hp.Ex(Fl.Val, vs => {Fl.Val.fun{a, b} == Fl.Val.ctor{Sl.Name.leaf(), vs} : Fl.Val}), label)
    case Fl.Val.exp{+a, +b}:
      K.ff(Hp.Ex(Fl.Val, vs => {Fl.Val.exp{a, b} == Fl.Val.ctor{Sl.Name.leaf(), vs} : Fl.Val}), label)
    case Fl.Val.nil{}:
      K.ff(Hp.Ex(Fl.Val, vs => {Fl.Val.nil{} == Fl.Val.ctor{Sl.Name.leaf(), vs} : Fl.Val}), label)
    case Fl.Val.con{+a, +b}:
      K.ff(Hp.Ex(Fl.Val, vs => {Fl.Val.con{a, b} == Fl.Val.ctor{Sl.Name.leaf(), vs} : Fl.Val}), label)
    case Fl.Val.nat{0n}:
      K.ff(Hp.Ex(Fl.Val, vs => {Fl.Val.nat{0n} == Fl.Val.ctor{Sl.Name.leaf(), vs} : Fl.Val}), label)
    case Fl.Val.nat{1n+(+n1)}:
      K.ff(Hp.Ex(Fl.Val, vs => {Fl.Val.nat{1n+n1} == Fl.Val.ctor{Sl.Name.leaf(), vs} : Fl.Val}), label)
    case Fl.Val.u32{U32{+w1}}:
      K.ff(Hp.Ex(Fl.Val, vs => {Fl.Val.u32{U32{w1}} == Fl.Val.ctor{Sl.Name.leaf(), vs} : Fl.Val}), label)
    case Fl.Val.word{0n, +w1}:
      K.ff(Hp.Ex(Fl.Val, vs => {Fl.Val.word{0n, w1} == Fl.Val.ctor{Sl.Name.leaf(), vs} : Fl.Val}), label)
    case Fl.Val.word{1n+(+n1), WCon{+c1, +w1}}:
      K.ff(Hp.Ex(Fl.Val, vs => {Fl.Val.word{1n+n1, WCon{c1, w1}} == Fl.Val.ctor{Sl.Name.leaf(), vs} : Fl.Val}), label)

def is.node(v: Fl.Val, label: Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(v)), Sl.Name.node()))) -> Hp.Ex(Fl.Val, vs => {v == Fl.Val.ctor{Sl.Name.node(), vs} : Fl.Val}):
  match v:
    case Fl.Val.ctor{+i1, +us}:
      (us, Equal.cong(List<&2, Word(8n)>, Fl.Val, i => Fl.Val.ctor{i, us}, i1, Sl.Name.node(), Nm.name.eq(i1, Sl.Name.node(), label)))
    case Fl.Val.lab{+a}:
      K.ff(Hp.Ex(Fl.Val, vs => {Fl.Val.lab{a} == Fl.Val.ctor{Sl.Name.node(), vs} : Fl.Val}), label)
    case Fl.Val.rfl{}:
      K.ff(Hp.Ex(Fl.Val, vs => {Fl.Val.rfl{} == Fl.Val.ctor{Sl.Name.node(), vs} : Fl.Val}), label)
    case Fl.Val.opq{}:
      K.ff(Hp.Ex(Fl.Val, vs => {Fl.Val.opq{} == Fl.Val.ctor{Sl.Name.node(), vs} : Fl.Val}), label)
    case Fl.Val.tup{+a, +b, +c}:
      K.ff(Hp.Ex(Fl.Val, vs => {Fl.Val.tup{a, b, c} == Fl.Val.ctor{Sl.Name.node(), vs} : Fl.Val}), label)
    case Fl.Val.odd{+a}:
      K.ff(Hp.Ex(Fl.Val, vs => {Fl.Val.odd{a} == Fl.Val.ctor{Sl.Name.node(), vs} : Fl.Val}), label)
    case Fl.Val.fun{+a, +b}:
      K.ff(Hp.Ex(Fl.Val, vs => {Fl.Val.fun{a, b} == Fl.Val.ctor{Sl.Name.node(), vs} : Fl.Val}), label)
    case Fl.Val.exp{+a, +b}:
      K.ff(Hp.Ex(Fl.Val, vs => {Fl.Val.exp{a, b} == Fl.Val.ctor{Sl.Name.node(), vs} : Fl.Val}), label)
    case Fl.Val.nil{}:
      K.ff(Hp.Ex(Fl.Val, vs => {Fl.Val.nil{} == Fl.Val.ctor{Sl.Name.node(), vs} : Fl.Val}), label)
    case Fl.Val.con{+a, +b}:
      K.ff(Hp.Ex(Fl.Val, vs => {Fl.Val.con{a, b} == Fl.Val.ctor{Sl.Name.node(), vs} : Fl.Val}), label)
    case Fl.Val.nat{0n}:
      K.ff(Hp.Ex(Fl.Val, vs => {Fl.Val.nat{0n} == Fl.Val.ctor{Sl.Name.node(), vs} : Fl.Val}), label)
    case Fl.Val.nat{1n+(+n1)}:
      K.ff(Hp.Ex(Fl.Val, vs => {Fl.Val.nat{1n+n1} == Fl.Val.ctor{Sl.Name.node(), vs} : Fl.Val}), label)
    case Fl.Val.u32{U32{+w1}}:
      K.ff(Hp.Ex(Fl.Val, vs => {Fl.Val.u32{U32{w1}} == Fl.Val.ctor{Sl.Name.node(), vs} : Fl.Val}), label)
    case Fl.Val.word{0n, +w1}:
      K.ff(Hp.Ex(Fl.Val, vs => {Fl.Val.word{0n, w1} == Fl.Val.ctor{Sl.Name.node(), vs} : Fl.Val}), label)
    case Fl.Val.word{1n+(+n1), WCon{+c1, +w1}}:
      K.ff(Hp.Ex(Fl.Val, vs => {Fl.Val.word{1n+n1, WCon{c1, w1}} == Fl.Val.ctor{Sl.Name.node(), vs} : Fl.Val}), label)

def leaf.go(+s: Sl.Fields, +ea: Nt.Exp, +r: Nat, +j: List<&2, Word(8n)>, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +c: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(Sl.Row.most(), room)), +us: Fl.Val, +w: Nt.Wd, +g: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{w} : Maybe<&2, Nt.Wd>}, holds: Ss.Here.holds(h, Re.Tree.of(Fl.Val.ctor{Sl.Name.leaf(), us}), w), +good: Ss.T(Re.Val.is_good(us, Re.Place.fields{})), +ge: Ss.T(Re.Val.is_good(e, Re.Place.held{})), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, c, q), two: Hp.Ex(Fl.Val, u => {us == Fl.Val.con{u, Fl.Val.nil{}} : Fl.Val})) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, us), fs}}, Nt.Ins.run(n, Sn.Gen.code(Sl.Arm.gen(s, Sl.Tree.leaf{}, r, j, ea, m, env, env2 => n2 => Sl.Code.gen(c, env2, k, n2))), ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match two:
    case Tuple{+u, q0}:
      +q = {q0 : {us == Fl.Val.con{u, Fl.Val.nil{}} : Fl.Val}}
      %Equal.sym(Fl.Val, us, Fl.Val.con{u, Fl.Val.nil{}}, q) : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, _), fs}}, Nt.Ins.run(n, Sn.Gen.code(Sl.Arm.gen(s, Sl.Tree.leaf{}, r, j, ea, m, env, env2 => n2 => Sl.Code.gen(c, env2, k, n2))), ls, Ss.Here.state(h), Ss.Fix.fs(x)))
      Op.leaf.hit(s, ea, r, j, x, fine, n, c, room, env, k, m, ls, h, e, fs, at, u, w, g, (%q : Ss.Here.holds(h, Re.Tree.of(Fl.Val.ctor{Sl.Name.leaf(), _}), w); holds), (%q : Ss.T(Re.Val.is_good(_, Re.Place.fields{})); good), ge, ih)

def leaf.of(+s: Sl.Fields, +ea: Nt.Exp, +r: Nat, +j: List<&2, Word(8n)>, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +c: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(Sl.Row.most(), room)), +v: Fl.Val, +w: Nt.Wd, +g: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{w} : Maybe<&2, Nt.Wd>}, holds: Ss.Here.holds(h, Re.Tree.of(v), w), +good: Ss.T(Re.Val.is_good(Val.fields(v), Re.Place.fields{})), +ge: Ss.T(Re.Val.is_good(e, Re.Place.held{})), len: {Fl.Val.length(Val.fields(v)) == 1n : Nat}, ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, c, q), what: Hp.Ex(Fl.Val, us => {v == Fl.Val.ctor{Sl.Name.leaf(), us} : Fl.Val})) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, Val.fields(v)), fs}}, Nt.Ins.run(n, Sn.Gen.code(Sl.Arm.gen(s, Sl.Tree.leaf{}, r, j, ea, m, env, env2 => n2 => Sl.Code.gen(c, env2, k, n2))), ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match what:
    case Tuple{+us, q0}:
      +q = {q0 : {v == Fl.Val.ctor{Sl.Name.leaf(), us} : Fl.Val}}
      %Equal.sym(Fl.Val, v, Fl.Val.ctor{Sl.Name.leaf(), us}, q) : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, Val.fields(_)), fs}}, Nt.Ins.run(n, Sn.Gen.code(Sl.Arm.gen(s, Sl.Tree.leaf{}, r, j, ea, m, env, env2 => n2 => Sl.Code.gen(c, env2, k, n2))), ls, Ss.Here.state(h), Ss.Fix.fs(x)))
      +good1 = {(%q : Ss.T(Re.Val.is_good(Val.fields(_), Re.Place.fields{})); good) : Ss.T(Re.Val.is_good(us, Re.Place.fields{}))}
      leaf.go(s, ea, r, j, x, fine, n, c, room, env, k, m, ls, h, e, fs, at, us, w, g, (%q : Ss.Here.holds(h, Re.Tree.of(_), w); holds), good1, ge, ih, Op.one.field(us, good1, (%q : {Fl.Val.length(Val.fields(_)) == 1n : Nat}; len)))

def node.go(+s: Sl.Fields, +ea: Nt.Exp, +r: Nat, +j: List<&2, Word(8n)>, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +c: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +us: Fl.Val, +w: Nt.Wd, +g: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{w} : Maybe<&2, Nt.Wd>}, holds: Ss.Here.holds(h, Re.Tree.of(Fl.Val.ctor{Sl.Name.node(), us}), w), +good: Ss.T(Re.Val.is_good(us, Re.Place.fields{})), +ge: Ss.T(Re.Val.is_good(e, Re.Place.held{})), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, c, q), two: Hp.Ex(Fl.Val, u => Hp.Ex(Fl.Val, v => {us == Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}} : Fl.Val}))) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, us), fs}}, Nt.Ins.run(n, Sn.Gen.code(Sl.Arm.gen(s, Sl.Tree.node{}, r, j, ea, m, env, env2 => n2 => Sl.Code.gen(c, env2, k, n2))), ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match two:
    case Tuple{+u, Tuple{+v, q0}}:
      +q = {q0 : {us == Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}} : Fl.Val}}
      %Equal.sym(Fl.Val, us, Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}, q) : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, _), fs}}, Nt.Ins.run(n, Sn.Gen.code(Sl.Arm.gen(s, Sl.Tree.node{}, r, j, ea, m, env, env2 => n2 => Sl.Code.gen(c, env2, k, n2))), ls, Ss.Here.state(h), Ss.Fix.fs(x)))
      Op.node.hit(s, ea, r, j, x, fine, n, c, room, env, k, m, ls, h, e, fs, at, u, v, w, g, (%q : Ss.Here.holds(h, Re.Tree.of(Fl.Val.ctor{Sl.Name.node(), _}), w); holds), (%q : Ss.T(Re.Val.is_good(_, Re.Place.fields{})); good), ge, ih)

def node.of(+s: Sl.Fields, +ea: Nt.Exp, +r: Nat, +j: List<&2, Word(8n)>, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +c: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +v: Fl.Val, +w: Nt.Wd, +g: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{w} : Maybe<&2, Nt.Wd>}, holds: Ss.Here.holds(h, Re.Tree.of(v), w), +good: Ss.T(Re.Val.is_good(Val.fields(v), Re.Place.fields{})), +ge: Ss.T(Re.Val.is_good(e, Re.Place.held{})), len: {Fl.Val.length(Val.fields(v)) == 2n : Nat}, ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, c, q), what: Hp.Ex(Fl.Val, us => {v == Fl.Val.ctor{Sl.Name.node(), us} : Fl.Val})) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, Val.fields(v)), fs}}, Nt.Ins.run(n, Sn.Gen.code(Sl.Arm.gen(s, Sl.Tree.node{}, r, j, ea, m, env, env2 => n2 => Sl.Code.gen(c, env2, k, n2))), ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match what:
    case Tuple{+us, q0}:
      +q = {q0 : {v == Fl.Val.ctor{Sl.Name.node(), us} : Fl.Val}}
      %Equal.sym(Fl.Val, v, Fl.Val.ctor{Sl.Name.node(), us}, q) : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, Val.fields(_)), fs}}, Nt.Ins.run(n, Sn.Gen.code(Sl.Arm.gen(s, Sl.Tree.node{}, r, j, ea, m, env, env2 => n2 => Sl.Code.gen(c, env2, k, n2))), ls, Ss.Here.state(h), Ss.Fix.fs(x)))
      +good1 = {(%q : Ss.T(Re.Val.is_good(Val.fields(_), Re.Place.fields{})); good) : Ss.T(Re.Val.is_good(us, Re.Place.fields{}))}
      node.go(s, ea, r, j, x, fine, n, c, room, env, k, m, ls, h, e, fs, at, us, w, g, (%q : Ss.Here.holds(h, Re.Tree.of(_), w); holds), good1, ge, ih, Op.two.fields(us, good1, (%q : {Fl.Val.length(Val.fields(_)) == 2n : Nat}; len)))

def plain.hit(s: Sl.Fields, ea: Nt.Exp, +v: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +c: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +live: Ss.Here.live(x, h), +r: Nat, +j: List<&2, Word(8n)>, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)),
  +no: {Sl.Tree.of(j, r) == Sl.Tree.none{} : Sl.Tree}, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), holds: Se.Exp.holds(ea, Re.Tree.of(v), ls, h), +g: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{Sv.Val.word(v, a)} : Maybe<&2, Nt.Wd>}, +hw: Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, a)),
  +label: Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(v)), j)), +len: {Fl.Val.length(Val.fields(v)) == r : Nat}, ge: Ss.T(Re.Val.is_good(e, Re.Place.held{})), es: {Sl.Fields.of(Nt.Special.of(j)) == s : Sl.Fields}, ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, c, q)) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, Val.fields(v)), fs}}, Nt.Ins.run(n, Sn.Gen.code(Sl.Arm.gen(s, Sl.Tree.none{}, r, j, ea, m, env, env2 => n2 => Sl.Code.gen(c, env2, k, n2))), ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match s ea:
    case Sl.Fields.load{} Nt.Exp.loc{+l}:
      ih(Sp.Pt{Sl.Env.with(Sl.Exp.loads(r, l, 0n), env), k, m, ls, h, Fl.Val.append(e, Val.fields(v)), fs}, arm.loads(v, x, room, env, k, m, ls, h, e, fs, at, r, j, l, Sv.Ad.a(a), kind.none(v, j, r, label, len, no), good,
        (%val.cell(v, a, kind.none(v, j, r, label, len, no)) : {Nt.State.exp(Ss.Here.state(h), Nt.Exp.loc{l}, ls) == Some{_} : Maybe<&2, Nt.Wd>}; g), (%val.cell(v, a, kind.none(v, j, r, label, len, no)) : Ss.Here.holds(h, Re.Tree.of(v), _); hw), label, len, ge, es))
    case Sl.Fields.let{} +ea0:
      arm.lets(v, x, fine, n, c, room, env, k, m, ls, h, e, fs, at, live, r, j, ea0, term, kind.none(v, j, r, label, len, no), good, holds, label, len, ge, ih)
    case Sl.Fields.load{} Nt.Exp.imm{+w1}:
      arm.lets(v, x, fine, n, c, room, env, k, m, ls, h, e, fs, at, live, r, j, Nt.Exp.imm{w1}, term, kind.none(v, j, r, label, len, no), good, holds, label, len, ge, ih)
    case Sl.Fields.load{} Nt.Exp.reg{+i1}:
      arm.lets(v, x, fine, n, c, room, env, k, m, ls, h, e, fs, at, live, r, j, Nt.Exp.reg{i1}, term, kind.none(v, j, r, label, len, no), good, holds, label, len, ge, ih)
    case Sl.Fields.load{} Nt.Exp.load{+x1, +i1}:
      arm.lets(v, x, fine, n, c, room, env, k, m, ls, h, e, fs, at, live, r, j, Nt.Exp.load{x1, i1}, term, kind.none(v, j, r, label, len, no), good, holds, label, len, ge, ih)
    case Sl.Fields.load{} Nt.Exp.field{+k1, +x1, +i1}:
      arm.lets(v, x, fine, n, c, room, env, k, m, ls, h, e, fs, at, live, r, j, Nt.Exp.field{k1, x1, i1}, term, kind.none(v, j, r, label, len, no), good, holds, label, len, ge, ih)
    case Sl.Fields.load{} Nt.Exp.byte{+x1, +y1}:
      arm.lets(v, x, fine, n, c, room, env, k, m, ls, h, e, fs, at, live, r, j, Nt.Exp.byte{x1, y1}, term, kind.none(v, j, r, label, len, no), good, holds, label, len, ge, ih)
    case Sl.Fields.load{} Nt.Exp.op{+o1, +x1, +y1}:
      arm.lets(v, x, fine, n, c, room, env, k, m, ls, h, e, fs, at, live, r, j, Nt.Exp.op{o1, x1, y1}, term, kind.none(v, j, r, label, len, no), good, holds, label, len, ge, ih)
    case Sl.Fields.load{} Nt.Exp.if{+o1, +x1, +y1, +u1, +v1}:
      arm.lets(v, x, fine, n, c, room, env, k, m, ls, h, e, fs, at, live, r, j, Nt.Exp.if{o1, x1, y1, u1, v1}, term, kind.none(v, j, r, label, len, no), good, holds, label, len, ge, ih)

def arm.kind(t: Sl.Tree, +s: Sl.Fields, +ea: Nt.Exp, +v: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +c: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +big: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(Vf.Tree.room(t), room)), +live: Ss.Here.live(x, h), +r: Nat, +j: List<&2, Word(8n)>, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)),
  +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), holds: Se.Exp.holds(ea, Re.Tree.of(v), ls, h), +g: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{Sv.Val.word(v, a)} : Maybe<&2, Nt.Wd>}, +hw: Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, a)),
  +label: Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(v)), j)), +len: {Fl.Val.length(Val.fields(v)) == r : Nat}, +ge: Ss.T(Re.Val.is_good(e, Re.Place.held{})), es: {Sl.Fields.of(Nt.Special.of(j)) == s : Sl.Fields}, ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, c, q), what: Mk.Is.of(t, j, r), et: {Sl.Tree.of(j, r) == t : Sl.Tree}) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, Val.fields(v)), fs}}, Nt.Ins.run(n, Sn.Gen.code(Sl.Arm.gen(s, t, r, j, ea, m, env, env2 => n2 => Sl.Code.gen(c, env2, k, n2))), ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match t what:
    case Sl.Tree.none{} _:
      plain.hit(s, ea, v, x, fine, n, c, room, env, k, m, ls, h, e, fs, at, live, r, j, a, term, et, good, holds, g, hw, label, len, ge, es, ih)
    case Sl.Tree.leaf{} Tuple{+ej, +er}:
      leaf.of(s, ea, r, j, x, fine, n, c, room, env, k, m, ls, h, e, fs, big, v, Sv.Val.word(v, a), g, hw, fields.are(Fl.Val.view(v), Sg.view.good(v, good)), ge, (%er : {Fl.Val.length(Val.fields(v)) == _ : Nat}; len), ih,
        is.leaf(v, (%ej : Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(v)), _)); label)))
    case Sl.Tree.node{} Tuple{+ej, +er}:
      node.of(s, ea, r, j, x, fine, n, c, room, env, k, m, ls, h, e, fs, at, v, Sv.Val.word(v, a), g, hw, fields.are(Fl.Val.view(v), Sg.view.good(v, good)), ge, (%er : {Fl.Val.length(Val.fields(v)) == _ : Nat}; len), ih,
        is.node(v, (%ej : Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(v)), _)); label)))

# the code of the case, once the constructor is the right one
def arm.hit(+s: Sl.Fields, +ea: Nt.Exp, +v: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +c: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +live: Ss.Here.live(x, h), +r: Nat, +j: List<&2, Word(8n)>, +big: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(Vf.Tree.room(Sl.Tree.of(j, r)), room)), +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)),
  +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), holds: Se.Exp.holds(ea, Re.Tree.of(v), ls, h), +g: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{Sv.Val.word(v, a)} : Maybe<&2, Nt.Wd>}, +hw: Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, a)),
  +label: Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(v)), j)), +len: {Fl.Val.length(Val.fields(v)) == r : Nat}, +ge: Ss.T(Re.Val.is_good(e, Re.Place.held{})), es: {Sl.Fields.of(Nt.Special.of(j)) == s : Sl.Fields}, ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, c, q)) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, Val.fields(v)), fs}}, Nt.Ins.run(n, Sn.Gen.code(Sl.Arm.gen(s, Sl.Tree.of(j, r), r, j, ea, m, env, env2 => n2 => Sl.Code.gen(c, env2, k, n2))), ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  arm.kind(Sl.Tree.of(j, r), s, ea, v, x, fine, n, c, room, env, k, m, ls, h, e, fs, at, big, live, r, j, a, term, good, holds, g, hw, label, len, ge, es, ih, Mk.of(j, r), {==})

# The three codes
# ---------------

# what Flow does when the name is the right one (b1), and the number of fields us too (b2)
def Arm.step(b1: Bool, b2: Bool, us: Fl.Val, c: Fl.Code, o: Fl.Code, d: Fl.Code, e: Fl.Val, fs: List<&2, Fl.Frame>) -> Fl.Step:
  match b1 b2:
    case True{} True{}:
      Fl.Step.next{Fl.State{c, Fl.Val.append(e, us), fs}}
    case True{} False{}:
      Fl.Step.next{Fl.State{o, e, fs}}
    case False{} _:
      Fl.Step.next{Fl.State{d, e, fs}}

def arm.if(b1: Bool, b2: Bool, +r: Nat, +us: Fl.Val, +c: Fl.Code, +o: Fl.Code, +d: Fl.Code, +e: Fl.Val, +fs: List<&2, Fl.Frame>, q: {Nat.is_eq(r, Fl.Val.length(us)) == b2 : Bool}) -> {Fl.Step.arm.if(b1, r, us, c, o, d, e, fs) == Arm.step(b1, b2, us, c, o, d, e, fs) : Fl.Step}:
  match b1 b2:
    case True{} True{}:
      %Equal.sym(Bool, Nat.is_eq(r, Fl.Val.length(us)), True{}, q) : {Fl.Step.arm.hit(_, us, c, o, e, fs) == Fl.Step.next{Fl.State{c, Fl.Val.append(e, us), fs}} : Fl.Step}
      {==}
    case True{} False{}:
      %Equal.sym(Bool, Nat.is_eq(r, Fl.Val.length(us)), False{}, q) : {Fl.Step.arm.hit(_, us, c, o, e, fs) == Fl.Step.next{Fl.State{o, e, fs}} : Fl.Step}
      {==}
    case False{} _:
      {==}

def pick.arm(b1: Bool, +us: Fl.Val, +c: Fl.Code, +o: Fl.Code, +d: Fl.Code, +e: Fl.Val, +fs: List<&2, Fl.Frame>) -> {Fl.Step.pick(b1, o, d, e, fs) == Arm.step(b1, False{}, us, c, o, d, e, fs) : Fl.Step}:
  match b1:
    case True{}:
      {==}
    case False{}:
      {==}

# the run of the tests of an arm; the first two codes are used when their tests say so
def arm.run(only: Bool, b1: Bool, b2: Bool, +x: Ss.Fix, +n: Nat, +us: Fl.Val, +c: Fl.Code, +o: Fl.Code, +d: Fl.Code, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +j: List<&2, Word(8n)>, +r: Nat, +ea: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +w: Nt.Wd,
  +g: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{w} : Maybe<&2, Nt.Wd>}, t1: {Nt.Test.run(Nt.Test.ctor{j}, w, Nt.Wd.none{}) == Some{b1} : Maybe<&2, Bool>}, t2: Ss.T(b1) -> {Nt.Test.run(Nt.Test.count{j, r}, w, Nt.Wd.none{}) == Some{b2} : Maybe<&2, Bool>},
  t3: {Nt.Test.run(Nt.Test.exact{j, r}, w, Nt.Wd.none{}) == Some{Bool.and(b1, b2)} : Maybe<&2, Bool>}, +z1: Nt.Ins, +z2: Nt.Ins, +z3: Nt.Ins, same: Ss.T(only) -> Ss.T(b1) -> Ss.T(Bool.not(b2)) -> {Nt.Ins.run(n, z3, ls, Ss.Here.state(h), Ss.Fix.fs(x)) == Nt.Ins.run(n, z2, ls, Ss.Here.state(h), Ss.Fix.fs(x)) : Nt.Res},
  i1: Ss.T(b1) -> Ss.T(b2) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, us), fs}}, Nt.Ins.run(n, z1, ls, Ss.Here.state(h), Ss.Fix.fs(x))), i2: Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{o, e, fs}}, Nt.Ins.run(n, z2, ls, Ss.Here.state(h), Ss.Fix.fs(x))), i3: Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, e, fs}}, Nt.Ins.run(n, z3, ls, Ss.Here.state(h), Ss.Fix.fs(x)))) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Arm.step(b1, b2, us, c, o, d, e, fs), Nt.Ins.run(n, Sl.Arm.ins(only, j, r, ea, z1, z2, z3), ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match only b1 b2:
    case True{} True{} True{}:
      St.ends.same(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, us), fs}}, Nt.Ins.run(n, Nt.Ins.if{Nt.Test.exact{j, r}, ea, Sl.Exp.any(), z1, z3}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, z1, ls, Ss.Here.state(h), Ss.Fix.fs(x)), St.run.one(n, True{}, Nt.Test.exact{j, r}, ea, z1, z3, ls, h, Ss.Fix.fs(x), w, g, t3), i1({==}, {==}))
    case True{} True{} False{}:
      St.ends.same(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{o, e, fs}}, Nt.Ins.run(n, Nt.Ins.if{Nt.Test.exact{j, r}, ea, Sl.Exp.any(), z1, z3}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, z3, ls, Ss.Here.state(h), Ss.Fix.fs(x)), St.run.one(n, False{}, Nt.Test.exact{j, r}, ea, z1, z3, ls, h, Ss.Fix.fs(x), w, g, t3), St.ends.same(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{o, e, fs}}, Nt.Ins.run(n, z3, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, z2, ls, Ss.Here.state(h), Ss.Fix.fs(x)), same({==}, {==}, {==}), i2))
    case True{} False{} _:
      St.ends.same(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, e, fs}}, Nt.Ins.run(n, Nt.Ins.if{Nt.Test.exact{j, r}, ea, Sl.Exp.any(), z1, z3}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, z3, ls, Ss.Here.state(h), Ss.Fix.fs(x)), St.run.one(n, False{}, Nt.Test.exact{j, r}, ea, z1, z3, ls, h, Ss.Fix.fs(x), w, g, t3), i3)
    case False{} True{} True{}:
      St.ends.same(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, us), fs}}, Nt.Ins.run(n, Nt.Ins.if{Nt.Test.ctor{j}, ea, Sl.Exp.any(), Nt.Ins.if{Nt.Test.count{j, r}, ea, Sl.Exp.any(), z1, z2}, z3}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Nt.Ins.if{Nt.Test.count{j, r}, ea, Sl.Exp.any(), z1, z2}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), St.run.one(n, True{}, Nt.Test.ctor{j}, ea, Nt.Ins.if{Nt.Test.count{j, r}, ea, Sl.Exp.any(), z1, z2}, z3, ls, h, Ss.Fix.fs(x), w, g, t1), St.ends.same(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, us), fs}}, Nt.Ins.run(n, Nt.Ins.if{Nt.Test.count{j, r}, ea, Sl.Exp.any(), z1, z2}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, z1, ls, Ss.Here.state(h), Ss.Fix.fs(x)), St.run.one(n, True{}, Nt.Test.count{j, r}, ea, z1, z2, ls, h, Ss.Fix.fs(x), w, g, t2({==})), i1({==}, {==})))
    case False{} True{} False{}:
      St.ends.same(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{o, e, fs}}, Nt.Ins.run(n, Nt.Ins.if{Nt.Test.ctor{j}, ea, Sl.Exp.any(), Nt.Ins.if{Nt.Test.count{j, r}, ea, Sl.Exp.any(), z1, z2}, z3}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Nt.Ins.if{Nt.Test.count{j, r}, ea, Sl.Exp.any(), z1, z2}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), St.run.one(n, True{}, Nt.Test.ctor{j}, ea, Nt.Ins.if{Nt.Test.count{j, r}, ea, Sl.Exp.any(), z1, z2}, z3, ls, h, Ss.Fix.fs(x), w, g, t1), St.ends.same(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{o, e, fs}}, Nt.Ins.run(n, Nt.Ins.if{Nt.Test.count{j, r}, ea, Sl.Exp.any(), z1, z2}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, z2, ls, Ss.Here.state(h), Ss.Fix.fs(x)), St.run.one(n, False{}, Nt.Test.count{j, r}, ea, z1, z2, ls, h, Ss.Fix.fs(x), w, g, t2({==})), i2))
    case False{} False{} _:
      St.ends.same(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, e, fs}}, Nt.Ins.run(n, Nt.Ins.if{Nt.Test.ctor{j}, ea, Sl.Exp.any(), Nt.Ins.if{Nt.Test.count{j, r}, ea, Sl.Exp.any(), z1, z2}, z3}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, z3, ls, Ss.Here.state(h), Ss.Fix.fs(x)), St.run.one(n, False{}, Nt.Test.ctor{j}, ea, Nt.Ins.if{Nt.Test.count{j, r}, ea, Sl.Exp.any(), z1, z2}, z3, ls, h, Ss.Fix.fs(x), w, g, t1), i3)

# a code that is stuck
def stuck.code(o: Fl.Code, +env: Sl.Env, +k: Nt.Exp, +m: Nat, h: Ss.T(Sl.Code.is_stuck(o))) -> {Sn.Gen.code(Sl.Code.gen(o, env, k, m)) == Sl.Ins.stuck() : Nt.Ins}:
  match o:
    case Fl.Code.stuck{}:
      {==}
    case Fl.Code.op{+o1, +c1}:
      K.ff({Sn.Gen.code(Sl.Code.gen(Fl.Code.op{o1, c1}, env, k, m)) == Sl.Ins.stuck() : Nt.Ins}, h)
    case Fl.Code.push{+f1, +as1, +c1}:
      K.ff({Sn.Gen.code(Sl.Code.gen(Fl.Code.push{f1, as1, c1}, env, k, m)) == Sl.Ins.stuck() : Nt.Ins}, h)
    case Fl.Code.open{+a1, +c1}:
      K.ff({Sn.Gen.code(Sl.Code.gen(Fl.Code.open{a1, c1}, env, k, m)) == Sl.Ins.stuck() : Nt.Ins}, h)
    case Fl.Code.split{+q1, +a1, +c1}:
      K.ff({Sn.Gen.code(Sl.Code.gen(Fl.Code.split{q1, a1, c1}, env, k, m)) == Sl.Ins.stuck() : Nt.Ins}, h)
    case Fl.Code.unpair{+a1, +c1}:
      K.ff({Sn.Gen.code(Sl.Code.gen(Fl.Code.unpair{a1, c1}, env, k, m)) == Sl.Ins.stuck() : Nt.Ins}, h)
    case Fl.Code.pair{+q1, +a1, +c1}:
      K.ff({Sn.Gen.code(Sl.Code.gen(Fl.Code.pair{q1, a1, c1}, env, k, m)) == Sl.Ins.stuck() : Nt.Ins}, h)
    case Fl.Code.data{+a1, +c1}:
      K.ff({Sn.Gen.code(Sl.Code.gen(Fl.Code.data{a1, c1}, env, k, m)) == Sl.Ins.stuck() : Nt.Ins}, h)
    case Fl.Code.rfl{+a1, +c1}:
      K.ff({Sn.Gen.code(Sl.Code.gen(Fl.Code.rfl{a1, c1}, env, k, m)) == Sl.Ins.stuck() : Nt.Ins}, h)
    case Fl.Code.mat{+a1, +j1, +c1, +d1}:
      K.ff({Sn.Gen.code(Sl.Code.gen(Fl.Code.mat{a1, j1, c1, d1}, env, k, m)) == Sl.Ins.stuck() : Nt.Ins}, h)
    case Fl.Code.norm{+a1, +c1}:
      K.ff({Sn.Gen.code(Sl.Code.gen(Fl.Code.norm{a1, c1}, env, k, m)) == Sl.Ins.stuck() : Nt.Ins}, h)
    case Fl.Code.arm{+a1, +j1, +n1, +c1, +o1, +d1}:
      K.ff({Sn.Gen.code(Sl.Code.gen(Fl.Code.arm{a1, j1, n1, c1, o1, d1}, env, k, m)) == Sl.Ins.stuck() : Nt.Ins}, h)
    case Fl.Code.more{+a1, +c1, +d1}:
      K.ff({Sn.Gen.code(Sl.Code.gen(Fl.Code.more{a1, c1, d1}, env, k, m)) == Sl.Ins.stuck() : Nt.Ins}, h)
    case Fl.Code.num{+t1, +a1, +c1, +d1}:
      K.ff({Sn.Gen.code(Sl.Code.gen(Fl.Code.num{t1, a1, c1, d1}, env, k, m)) == Sl.Ins.stuck() : Nt.Ins}, h)
    case Fl.Code.test{+r1, +a1, +b1, +c1, +d1}:
      K.ff({Sn.Gen.code(Sl.Code.gen(Fl.Code.test{r1, a1, b1, c1, d1}, env, k, m)) == Sl.Ins.stuck() : Nt.Ins}, h)
    case Fl.Code.len{+a1, +c1, +d1}:
      K.ff({Sn.Gen.code(Sl.Code.gen(Fl.Code.len{a1, c1, d1}, env, k, m)) == Sl.Ins.stuck() : Nt.Ins}, h)
    case Fl.Code.at{+a1, +x1, +i1, +c1, +d1}:
      K.ff({Sn.Gen.code(Sl.Code.gen(Fl.Code.at{a1, x1, i1, c1, d1}, env, k, m)) == Sl.Ins.stuck() : Nt.Ins}, h)
    case Fl.Code.put{+a1, +x1, +i1, +v1, +c1, +d1}:
      K.ff({Sn.Gen.code(Sl.Code.gen(Fl.Code.put{a1, x1, i1, v1, c1, d1}, env, k, m)) == Sl.Ins.stuck() : Nt.Ins}, h)
    case Fl.Code.ret{+a1}:
      K.ff({Sn.Gen.code(Sl.Code.gen(Fl.Code.ret{a1}, env, k, m)) == Sl.Ins.stuck() : Nt.Ins}, h)
    case Fl.Code.eval{+a1}:
      K.ff({Sn.Gen.code(Sl.Code.gen(Fl.Code.eval{a1}, env, k, m)) == Sl.Ins.stuck() : Nt.Ins}, h)
    case Fl.Code.app{+d1, +a1, +b1}:
      K.ff({Sn.Gen.code(Sl.Code.gen(Fl.Code.app{d1, a1, b1}, env, k, m)) == Sl.Ins.stuck() : Nt.Ins}, h)
    case Fl.Code.apply{+t1, +a1, +b1}:
      K.ff({Sn.Gen.code(Sl.Code.gen(Fl.Code.apply{t1, a1, b1}, env, k, m)) == Sl.Ins.stuck() : Nt.Ins}, h)
    case Fl.Code.jump{+f1, +as1}:
      K.ff({Sn.Gen.code(Sl.Code.gen(Fl.Code.jump{f1, as1}, env, k, m)) == Sl.Ins.stuck() : Nt.Ins}, h)
    case Fl.Code.min{+a1, +b1}:
      K.ff({Sn.Gen.code(Sl.Code.gen(Fl.Code.min{a1, b1}, env, k, m)) == Sl.Ins.stuck() : Nt.Ins}, h)

def exact.test(+v: Fl.Val, +i1: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +r: Nat, +a: Sv.Ad, term: Ss.T(Fl.Val.is_term(v)), name: {Sv.View.label(Fl.Val.view(v)) == Some{i1} : Maybe<&2, List<&2, Word(8n)>>}) ->
  {Nt.Test.run(Nt.Test.exact{j, r}, Sk.Seen(Sl.Tree.named(j), Sv.Val.word(v, a)), Nt.Wd.none{}) == Some{Bool.and(Sd.Name.is_eq(i1, j), Nat.is_eq(r, Fl.Val.length(Val.fields(v))))} : Maybe<&2, Bool>}:
  %count.fields(Fl.Val.view(v)) : {Nt.Test.run(Nt.Test.exact{j, r}, Sk.Seen(Sl.Tree.named(j), Sv.Val.word(v, a)), Nt.Wd.none{}) == Some{Bool.and(Sd.Name.is_eq(i1, j), Nat.is_eq(r, _))} : Maybe<&2, Bool>}
  %name : {Nt.Test.run(Nt.Test.exact{j, r}, Sk.Seen(Sl.Tree.named(j), Sv.Val.word(v, a)), Nt.Wd.none{}) == Some{Bool.and(Nt.Label.is(_, j), Nat.is_eq(r, Sv.View.count(Fl.Val.view(v))))} : Maybe<&2, Bool>}
  Sk.test.exact(v, j, r, a, term)

def count.test(+v: Fl.Val, +i1: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +r: Nat, +a: Sv.Ad, term: Ss.T(Fl.Val.is_term(v)), name: {Sv.View.label(Fl.Val.view(v)) == Some{i1} : Maybe<&2, List<&2, Word(8n)>>}, label: Ss.T(Sd.Name.is_eq(i1, j))) ->
  {Nt.Test.run(Nt.Test.count{j, r}, Sk.Seen(Sl.Tree.named(j), Sv.Val.word(v, a)), Nt.Wd.none{}) == Some{Nat.is_eq(r, Fl.Val.length(Val.fields(v)))} : Maybe<&2, Bool>}:
  %count.fields(Fl.Val.view(v)) : {Nt.Test.run(Nt.Test.count{j, r}, Sk.Seen(Sl.Tree.named(j), Sv.Val.word(v, a)), Nt.Wd.none{}) == Some{Nat.is_eq(r, _)} : Maybe<&2, Bool>}
  %label : {Nt.Test.run(Nt.Test.count{j, r}, Sk.Seen(Sl.Tree.named(j), Sv.Val.word(v, a)), Nt.Wd.none{}) == Nt.Test.count.if(_, r, Sv.View.count(Fl.Val.view(v))) : Maybe<&2, Bool>}
  %name : {Nt.Test.run(Nt.Test.count{j, r}, Sk.Seen(Sl.Tree.named(j), Sv.Val.word(v, a)), Nt.Wd.none{}) == Nt.Test.count.if(Nt.Label.is(_, j), r, Sv.View.count(Fl.Val.view(v))) : Maybe<&2, Bool>}
  Sk.test.count(v, j, r, a, term)

# Values of one name in the cases of others
# ----------------------------------------

# the word w is one of the name i1: of a constructor whose number of fields is not r, or of a pair
# that is none
def Named(+w: Nt.Wd, +i1: List<&2, Word(8n)>, +r: Nat) -> Data:
  Either<&2, &2, {w == Nt.Wd.odd{i1} : Nt.Wd}, Sigma<&2, &2, Fl.Val, v => Sigma<&2, &2, Sv.Ad, a => Sigma<&2, &2, {w == Sv.Val.word(v, a) : Nt.Wd}, _ => Sigma<&2, &2, Ss.T(Fl.Val.is_term(v)), _ => Sigma<&2, &2, {Sv.View.label(Fl.Val.view(v)) == Some{i1} : Maybe<&2, List<&2, Word(8n)>>}, _ => {Nat.is_eq(r, Fl.Val.length(Val.fields(v))) == False{} : Bool}>>>>>>

# a pair that is no constructor is seen as itself
def seen.odd(t: Sl.Tree, +o: Nt.Test, +i1: List<&2, Word(8n)>) -> {Nt.Test.run(o, Sk.Seen(t, Nt.Wd.odd{i1}), Nt.Wd.none{}) == Nt.Test.run(o, Nt.Wd.odd{i1}, Nt.Wd.none{}) : Maybe<&2, Bool>}:
  match t:
    case Sl.Tree.none{}:
      {==}
    case Sl.Tree.leaf{}:
      {==}
    case Sl.Tree.node{}:
      {==}

# the test for an array says if w is one
def named.known(+w: Nt.Wd, +i1: List<&2, Word(8n)>, +r: Nat, h: Named(w, i1, r)) -> Sk.Is.known(w):
  match h:
    case Inl{e}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.odd{i1}, e) : Sk.Is.known(_)
      {==}
    case Inr{Tuple{+v, Tuple{+a, Tuple{e, Tuple{t, _}}}}}:
      %Equal.sym(Nt.Wd, w, Sv.Val.word(v, a), e) : Sk.Is.known(_)
      Sk.known(v, a, t)

# the label test
def named.ctor(+w: Nt.Wd, +i1: List<&2, Word(8n)>, +r: Nat, +i: List<&2, Word(8n)>, h: Named(w, i1, r)) -> {Nt.Test.run(Nt.Test.ctor{i}, Sk.Seen(Sl.Tree.named(i), w), Nt.Wd.none{}) == Some{Sd.Name.is_eq(i1, i)} : Maybe<&2, Bool>}:
  match h:
    case Inl{e}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.odd{i1}, e) : {Nt.Test.run(Nt.Test.ctor{i}, Sk.Seen(Sl.Tree.named(i), _), Nt.Wd.none{}) == Some{Sd.Name.is_eq(i1, i)} : Maybe<&2, Bool>}
      seen.odd(Sl.Tree.named(i), Nt.Test.ctor{i}, i1)
    case Inr{Tuple{+v, Tuple{+a, Tuple{e, Tuple{t, Tuple{+name, _}}}}}}:
      %Equal.sym(Nt.Wd, w, Sv.Val.word(v, a), e) : {Nt.Test.run(Nt.Test.ctor{i}, Sk.Seen(Sl.Tree.named(i), _), Nt.Wd.none{}) == Some{Sd.Name.is_eq(i1, i)} : Maybe<&2, Bool>}
      %name : {Nt.Test.run(Nt.Test.ctor{i}, Sk.Seen(Sl.Tree.named(i), Sv.Val.word(v, a)), Nt.Wd.none{}) == Some{Nt.Label.is(_, i)} : Maybe<&2, Bool>}
      Sk.test.ctor(v, i, a, t)

# the exact test of another name fails
def named.exact(+w: Nt.Wd, +i1: List<&2, Word(8n)>, +r: Nat, +i: List<&2, Word(8n)>, +q: Nat, +ne: {Sd.Name.is_eq(i1, i) == False{} : Bool}, h: Named(w, i1, r)) -> {Nt.Test.run(Nt.Test.exact{i, q}, Sk.Seen(Sl.Tree.named(i), w), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}:
  match h:
    case Inl{e}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.odd{i1}, e) : {Nt.Test.run(Nt.Test.exact{i, q}, Sk.Seen(Sl.Tree.named(i), _), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}
      seen.odd(Sl.Tree.named(i), Nt.Test.exact{i, q}, i1)
    case Inr{Tuple{+v, Tuple{+a, Tuple{e, Tuple{t, Tuple{+name, _}}}}}}:
      %Equal.sym(Nt.Wd, w, Sv.Val.word(v, a), e) : {Nt.Test.run(Nt.Test.exact{i, q}, Sk.Seen(Sl.Tree.named(i), _), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}
      Equal.trans(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.exact{i, q}, Sk.Seen(Sl.Tree.named(i), Sv.Val.word(v, a)), Nt.Wd.none{}), Some{Bool.and(Sd.Name.is_eq(i1, i), Nat.is_eq(q, Fl.Val.length(Val.fields(v))))}, Some{False{}}, exact.test(v, i1, i, q, a, t, name),
        (%Equal.sym(Bool, Sd.Name.is_eq(i1, i), False{}, ne) : {Some{Bool.and(_, Nat.is_eq(q, Fl.Val.length(Val.fields(v))))} == Some{False{}} : Maybe<&2, Bool>}; {==}))

# and so do the tests of the number r
def named.exact.r(+w: Nt.Wd, +i1: List<&2, Word(8n)>, +r: Nat, +i: List<&2, Word(8n)>, h: Named(w, i1, r)) -> {Nt.Test.run(Nt.Test.exact{i, r}, Sk.Seen(Sl.Tree.named(i), w), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}:
  match h:
    case Inl{e}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.odd{i1}, e) : {Nt.Test.run(Nt.Test.exact{i, r}, Sk.Seen(Sl.Tree.named(i), _), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}
      seen.odd(Sl.Tree.named(i), Nt.Test.exact{i, r}, i1)
    case Inr{Tuple{+v, Tuple{+a, Tuple{e, Tuple{t, Tuple{+name, few}}}}}}:
      %Equal.sym(Nt.Wd, w, Sv.Val.word(v, a), e) : {Nt.Test.run(Nt.Test.exact{i, r}, Sk.Seen(Sl.Tree.named(i), _), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}
      Equal.trans(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.exact{i, r}, Sk.Seen(Sl.Tree.named(i), Sv.Val.word(v, a)), Nt.Wd.none{}), Some{Bool.and(Sd.Name.is_eq(i1, i), Nat.is_eq(r, Fl.Val.length(Val.fields(v))))}, Some{False{}}, exact.test(v, i1, i, r, a, t, name),
        (%Equal.sym(Bool, Nat.is_eq(r, Fl.Val.length(Val.fields(v))), False{}, few) : {Some{Bool.and(Sd.Name.is_eq(i1, i), _)} == Some{False{}} : Maybe<&2, Bool>};
          %Equal.sym(Bool, Bool.and(Sd.Name.is_eq(i1, i), False{}), False{}, K.and.f(Sd.Name.is_eq(i1, i))) : {Some{_} == Some{False{}} : Maybe<&2, Bool>}; {==}))

def named.count(+w: Nt.Wd, +i1: List<&2, Word(8n)>, +r: Nat, +i: List<&2, Word(8n)>, h: Named(w, i1, r), l: Ss.T(Sd.Name.is_eq(i1, i))) -> {Nt.Test.run(Nt.Test.count{i, r}, Sk.Seen(Sl.Tree.named(i), w), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}:
  match h:
    case Inl{e}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.odd{i1}, e) : {Nt.Test.run(Nt.Test.count{i, r}, Sk.Seen(Sl.Tree.named(i), _), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}
      seen.odd(Sl.Tree.named(i), Nt.Test.count{i, r}, i1)
    case Inr{Tuple{+v, Tuple{+a, Tuple{e, Tuple{t, Tuple{+name, few}}}}}}:
      %Equal.sym(Nt.Wd, w, Sv.Val.word(v, a), e) : {Nt.Test.run(Nt.Test.count{i, r}, Sk.Seen(Sl.Tree.named(i), _), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}
      %few : {Nt.Test.run(Nt.Test.count{i, r}, Sk.Seen(Sl.Tree.named(i), Sv.Val.word(v, a)), Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}
      count.test(v, i1, i, r, a, t, name, l)

# a case that is not for w: b says if the name fits
def arm.pass(only: Bool, b: Bool, +i: List<&2, Word(8n)>, +r: Nat, +ea: Nt.Exp, +z1: Nt.Ins, +z2: Nt.Ins, +z3: Nt.Ins, +z: Nt.Ins, +n: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, +g: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{w} : Maybe<&2, Nt.Wd>},
  t1: {Nt.Test.run(Nt.Test.ctor{i}, w, Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>}, t2: Ss.T(b) -> {Nt.Test.run(Nt.Test.count{i, r}, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, t3: {Nt.Test.run(Nt.Test.exact{i, r}, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>},
  e2: Ss.T(b) -> {Nt.Ins.run(n, z2, ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, z, ls, Ss.Here.state(h), fs) : Nt.Res}, e3: {Nt.Ins.run(n, z3, ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, z, ls, Ss.Here.state(h), fs) : Nt.Res}) ->
  {Nt.Ins.run(n, Sl.Arm.ins(only, i, r, ea, z1, z2, z3), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, z, ls, Ss.Here.state(h), fs) : Nt.Res}:
  match only b:
    case True{} _:
      Equal.trans(Nt.Res, Nt.Ins.run(n, Nt.Ins.if{Nt.Test.exact{i, r}, ea, Sl.Exp.any(), z1, z3}, ls, Ss.Here.state(h), fs), Nt.Ins.run(n, z3, ls, Ss.Here.state(h), fs), Nt.Ins.run(n, z, ls, Ss.Here.state(h), fs), St.run.one(n, False{}, Nt.Test.exact{i, r}, ea, z1, z3, ls, h, fs, w, g, t3), e3)
    case False{} True{}:
      Equal.trans(Nt.Res, Nt.Ins.run(n, Nt.Ins.if{Nt.Test.ctor{i}, ea, Sl.Exp.any(), Nt.Ins.if{Nt.Test.count{i, r}, ea, Sl.Exp.any(), z1, z2}, z3}, ls, Ss.Here.state(h), fs), Nt.Ins.run(n, Nt.Ins.if{Nt.Test.count{i, r}, ea, Sl.Exp.any(), z1, z2}, ls, Ss.Here.state(h), fs), Nt.Ins.run(n, z, ls, Ss.Here.state(h), fs),
        St.run.one(n, True{}, Nt.Test.ctor{i}, ea, Nt.Ins.if{Nt.Test.count{i, r}, ea, Sl.Exp.any(), z1, z2}, z3, ls, h, fs, w, g, t1),
        Equal.trans(Nt.Res, Nt.Ins.run(n, Nt.Ins.if{Nt.Test.count{i, r}, ea, Sl.Exp.any(), z1, z2}, ls, Ss.Here.state(h), fs), Nt.Ins.run(n, z2, ls, Ss.Here.state(h), fs), Nt.Ins.run(n, z, ls, Ss.Here.state(h), fs), St.run.one(n, False{}, Nt.Test.count{i, r}, ea, z1, z2, ls, h, fs, w, g, t2({==})), e2({==})))
    case False{} False{}:
      Equal.trans(Nt.Res, Nt.Ins.run(n, Nt.Ins.if{Nt.Test.ctor{i}, ea, Sl.Exp.any(), Nt.Ins.if{Nt.Test.count{i, r}, ea, Sl.Exp.any(), z1, z2}, z3}, ls, Ss.Here.state(h), fs), Nt.Ins.run(n, z3, ls, Ss.Here.state(h), fs), Nt.Ins.run(n, z, ls, Ss.Here.state(h), fs),
        St.run.one(n, False{}, Nt.Test.ctor{i}, ea, Nt.Ins.if{Nt.Test.count{i, r}, ea, Sl.Exp.any(), z1, z2}, z3, ls, h, fs, w, g, t1), e3)

def not.false(b: Bool, h: Ss.T(Bool.not(b))) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{}:
      {==}

# the same for a case that Arm.is_apart lets pass; o: its second code
def arm.apart(same: Bool, +only: Bool, +i: List<&2, Word(8n)>, +q: Nat, +r: Nat, +o: Fl.Code, +ea: Nt.Exp, +z1: Nt.Ins, +z3: Nt.Ins, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +n: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, +i1: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +ij: {i1 == j : List<&2, Word(8n)>}, +named: Named(w, i1, r), +g: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{w} : Maybe<&2, Nt.Wd>},
  +es: {Nat.is_eq(q, r) == same : Bool}, +t: Ss.T(Sl.Arm.is_apart(same, o, i, j)), e3: {Nt.Ins.run(n, z3, ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}) ->
  {Nt.Ins.run(n, Sl.Arm.ins(only, i, q, Sl.Exp.seen(Sl.Tree.named(i), ea), z1, Sn.Gen.code(Sl.Code.gen(o, env, k, m)), z3), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}:
  match same:
    case True{}:
      %Equal.sym(Nat, q, r, K.eq.nat(q, r, es)) : {Nt.Ins.run(n, Sl.Arm.ins(only, i, _, Sl.Exp.seen(Sl.Tree.named(i), ea), z1, Sn.Gen.code(Sl.Code.gen(o, env, k, m)), z3), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}
      arm.pass(only, Sd.Name.is_eq(i1, i), i, r, Sl.Exp.seen(Sl.Tree.named(i), ea), z1, Sn.Gen.code(Sl.Code.gen(o, env, k, m)), z3, Sl.Ins.stuck(), n, ls, h, fs, Sk.Seen(Sl.Tree.named(i), w), Sk.seen.exp(Sl.Tree.named(i), h, ea, ls, w, g, named.known(w, i1, r, named)), named.ctor(w, i1, r, i, named), l => named.count(w, i1, r, i, named, l), named.exact.r(w, i1, r, i, named),
        _ => (%Equal.sym(Nt.Ins, Sn.Gen.code(Sl.Code.gen(o, env, k, m)), Sl.Ins.stuck(), stuck.code(o, env, k, m, t)) : {Nt.Ins.run(n, _, ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}; {==}), e3)
    case False{}:
      +ne = {(%Equal.sym(List<&2, Word(8n)>, i1, j, ij) : {Sd.Name.is_eq(_, i) == False{} : Bool}; Np.name.sym(i, j, (%Np.same.is(i, j) : {_ == False{} : Bool}; not.false(Na.Name.same(i, j), t) : {Sd.Name.is_eq(i, j) == False{} : Bool}))) : {Sd.Name.is_eq(i1, i) == False{} : Bool}}
      arm.pass(only, False{}, i, q, Sl.Exp.seen(Sl.Tree.named(i), ea), z1, Sn.Gen.code(Sl.Code.gen(o, env, k, m)), z3, Sl.Ins.stuck(), n, ls, h, fs, Sk.Seen(Sl.Tree.named(i), w), Sk.seen.exp(Sl.Tree.named(i), h, ea, ls, w, g, named.known(w, i1, r, named)), (%ne : {Nt.Test.run(Nt.Test.ctor{i}, Sk.Seen(Sl.Tree.named(i), w), Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; named.ctor(w, i1, r, i, named)), l => K.ff({Nt.Test.run(Nt.Test.count{i, q}, Sk.Seen(Sl.Tree.named(i), w), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, l), named.exact(w, i1, r, i, q, ne, named),
        l => K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(o, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, l), e3)

def atom.same(a: Fl.Atom, b: Fl.Atom, h: Ss.T(Sl.Atom.is_same(a, b))) -> {a == b : Fl.Atom}:
  match a b:
    case Fl.Atom.loc{+i} Fl.Atom.loc{+j}:
      Equal.cong(Nat, Fl.Atom, n => Fl.Atom.loc{n}, i, j, K.eq.nat(i, j, h))
    case Fl.Atom.loc{+i} Fl.Atom.imm{+v}:
      K.ff({Fl.Atom.loc{i} == Fl.Atom.imm{v} : Fl.Atom}, h)
    case Fl.Atom.imm{+u} Fl.Atom.loc{+j}:
      K.ff({Fl.Atom.imm{u} == Fl.Atom.loc{j} : Fl.Atom}, h)
    case Fl.Atom.imm{+u} Fl.Atom.imm{+v}:
      K.ff({Fl.Atom.imm{u} == Fl.Atom.imm{v} : Fl.Atom}, h)

# FACT: a code that has no result for w runs as a stuck one
def without.run(l: Nat, c: Fl.Code, +a: Fl.Atom, +j: List<&2, Word(8n)>, +r: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +n: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, +i1: List<&2, Word(8n)>, +ij: {i1 == j : List<&2, Word(8n)>}, +named: Named(w, i1, r),
  +g: {Nt.State.exp(Ss.Here.state(h), Sl.Atom.exp(env, a), ls) == Some{w} : Maybe<&2, Nt.Wd>}, +t: Ss.T(Sl.Code.is_without(l, c, a, j, r))) ->
  {Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(c, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}:
  match l c:
    case 0n Fl.Code.stuck{}:
      {==}
    case 1n+_ Fl.Code.stuck{}:
      {==}
    case 1n+(+p) Fl.Code.arm{+b, +i, +q, +c1, +o1, +d1}:
      +x2 = Sl.Arm.is_apart(Nat.is_eq(q, r), o1, i, j)
      +x3 = Sl.Code.is_without(p, d1, a, j, r)
      +t2 = K.and.r(Sl.Atom.is_same(a, b), Bool.and(x2, x3), t)
      +gb = {(%atom.same(a, b, K.and.l(Sl.Atom.is_same(a, b), Bool.and(x2, x3), t)) : {Nt.State.exp(Ss.Here.state(h), Sl.Atom.exp(env, _), ls) == Some{w} : Maybe<&2, Nt.Wd>}; g) : {Nt.State.exp(Ss.Here.state(h), Sl.Atom.exp(env, b), ls) == Some{w} : Maybe<&2, Nt.Wd>}}
      +ea = Sl.Atom.exp(env, b)
      +g1 = Sl.Arm.gen(Sl.Fields.of(Nt.Special.of(i)), Sl.Tree.of(i, q), q, i, ea, m, env, env2 => n2 => Sl.Code.gen(c1, env2, k, n2))
      +g2 = Sl.Code.gen(o1, env, k, m)
      +g3 = Sl.Code.gen(d1, env, k, m)
      +only = Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(i)), o1, d1, b, i, q)
      %Equal.sym(Nt.Ins, Sn.Gen.code(Sl.Gen.or3(g1, g2, g3, ch => co => cm => Sl.Arm.ins(only, i, q, Sl.Exp.seen(Sl.Tree.named(i), ea), ch, co, cm))), Sl.Arm.ins(only, i, q, Sl.Exp.seen(Sl.Tree.named(i), ea), Sn.Gen.code(g1), Sn.Gen.code(g2), Sn.Gen.code(g3)), Sn.code.or3(g1, g2, g3, ch => co => cm => Sl.Arm.ins(only, i, q, Sl.Exp.seen(Sl.Tree.named(i), ea), ch, co, cm))) :
        {Nt.Ins.run(n, _, ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}
      arm.apart(Nat.is_eq(q, r), only, i, q, r, o1, ea, Sn.Gen.code(g1), Sn.Gen.code(g3), env, k, m, n, ls, h, fs, w, i1, j, ij, named, gb, {==}, K.and.l(x2, x3, t2),
        without.run(p, d1, a, j, r, env, k, m, n, ls, h, fs, w, i1, ij, named, g, K.and.r(x2, x3, t2)))
    case 0n Fl.Code.arm{+b, +i, +q, +c1, +o1, +d1}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(Fl.Code.arm{b, i, q, c1, o1, d1}, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 0n Fl.Code.op{+o1, +c1}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(Fl.Code.op{o1, c1}, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 1n+(+p) Fl.Code.op{+o1, +c1}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(Fl.Code.op{o1, c1}, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 0n Fl.Code.push{+f1, +as1, +c1}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(Fl.Code.push{f1, as1, c1}, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 1n+(+p) Fl.Code.push{+f1, +as1, +c1}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(Fl.Code.push{f1, as1, c1}, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 0n Fl.Code.open{+a1, +c1}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(Fl.Code.open{a1, c1}, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 1n+(+p) Fl.Code.open{+a1, +c1}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(Fl.Code.open{a1, c1}, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 0n Fl.Code.split{+q1, +a1, +c1}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(Fl.Code.split{q1, a1, c1}, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 1n+(+p) Fl.Code.split{+q1, +a1, +c1}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(Fl.Code.split{q1, a1, c1}, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 0n Fl.Code.unpair{+a1, +c1}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(Fl.Code.unpair{a1, c1}, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 1n+(+p) Fl.Code.unpair{+a1, +c1}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(Fl.Code.unpair{a1, c1}, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 0n Fl.Code.pair{+q1, +a1, +c1}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(Fl.Code.pair{q1, a1, c1}, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 1n+(+p) Fl.Code.pair{+q1, +a1, +c1}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(Fl.Code.pair{q1, a1, c1}, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 0n Fl.Code.data{+a1, +c1}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(Fl.Code.data{a1, c1}, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 1n+(+p) Fl.Code.data{+a1, +c1}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(Fl.Code.data{a1, c1}, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 0n Fl.Code.rfl{+a1, +c1}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(Fl.Code.rfl{a1, c1}, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 1n+(+p) Fl.Code.rfl{+a1, +c1}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(Fl.Code.rfl{a1, c1}, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 0n Fl.Code.mat{+a1, +j1, +c1, +d1}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(Fl.Code.mat{a1, j1, c1, d1}, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 1n+(+p) Fl.Code.mat{+a1, +j1, +c1, +d1}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(Fl.Code.mat{a1, j1, c1, d1}, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 0n Fl.Code.norm{+a1, +c1}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(Fl.Code.norm{a1, c1}, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 1n+(+p) Fl.Code.norm{+a1, +c1}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(Fl.Code.norm{a1, c1}, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 0n Fl.Code.more{+a1, +c1, +d1}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(Fl.Code.more{a1, c1, d1}, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 1n+(+p) Fl.Code.more{+a1, +c1, +d1}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(Fl.Code.more{a1, c1, d1}, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 0n Fl.Code.num{+t1, +a1, +c1, +d1}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(Fl.Code.num{t1, a1, c1, d1}, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 1n+(+p) Fl.Code.num{+t1, +a1, +c1, +d1}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(Fl.Code.num{t1, a1, c1, d1}, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 0n Fl.Code.test{+r1, +a1, +b1, +c1, +d1}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(Fl.Code.test{r1, a1, b1, c1, d1}, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 1n+(+p) Fl.Code.test{+r1, +a1, +b1, +c1, +d1}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(Fl.Code.test{r1, a1, b1, c1, d1}, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 0n Fl.Code.len{+a1, +c1, +d1}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(Fl.Code.len{a1, c1, d1}, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 1n+(+p) Fl.Code.len{+a1, +c1, +d1}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(Fl.Code.len{a1, c1, d1}, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 0n Fl.Code.at{+a1, +x1, +u1, +c1, +d1}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(Fl.Code.at{a1, x1, u1, c1, d1}, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 1n+(+p) Fl.Code.at{+a1, +x1, +u1, +c1, +d1}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(Fl.Code.at{a1, x1, u1, c1, d1}, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 0n Fl.Code.put{+a1, +x1, +u1, +v1, +c1, +d1}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(Fl.Code.put{a1, x1, u1, v1, c1, d1}, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 1n+(+p) Fl.Code.put{+a1, +x1, +u1, +v1, +c1, +d1}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(Fl.Code.put{a1, x1, u1, v1, c1, d1}, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 0n Fl.Code.ret{+a1}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(Fl.Code.ret{a1}, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 1n+(+p) Fl.Code.ret{+a1}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(Fl.Code.ret{a1}, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 0n Fl.Code.eval{+a1}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(Fl.Code.eval{a1}, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 1n+(+p) Fl.Code.eval{+a1}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(Fl.Code.eval{a1}, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 0n Fl.Code.app{+d1, +a1, +b1}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(Fl.Code.app{d1, a1, b1}, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 1n+(+p) Fl.Code.app{+d1, +a1, +b1}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(Fl.Code.app{d1, a1, b1}, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 0n Fl.Code.apply{+t1, +a1, +b1}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(Fl.Code.apply{t1, a1, b1}, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 1n+(+p) Fl.Code.apply{+t1, +a1, +b1}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(Fl.Code.apply{t1, a1, b1}, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 0n Fl.Code.jump{+f1, +as1}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(Fl.Code.jump{f1, as1}, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 1n+(+p) Fl.Code.jump{+f1, +as1}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(Fl.Code.jump{f1, as1}, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 0n Fl.Code.min{+a1, +b1}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(Fl.Code.min{a1, b1}, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)
    case 1n+(+p) Fl.Code.min{+a1, +b1}:
      K.ff({Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(Fl.Code.min{a1, b1}, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) : Nt.Res}, t)

# the third code runs as the second one, for a value of the name j with another number of fields
def out.same(+l: Nat, +o: Fl.Code, +d: Fl.Code, +b: Fl.Atom, +j: List<&2, Word(8n)>, +r: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +n: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, +i1: List<&2, Word(8n)>, +named: Named(w, i1, r), +ea: Nt.Exp, +eb: {Sl.Atom.exp(env, b) == ea : Nt.Exp},
  +g: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{w} : Maybe<&2, Nt.Wd>}, +t: Ss.T(Sl.Code.is_stuck(o) && Sl.Code.is_without(l, d, b, j, r)), +q: Ss.T(Sd.Name.is_eq(i1, j))) -> {Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(d, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(o, env, k, m)), ls, Ss.Here.state(h), fs) : Nt.Res}:
  %Equal.sym(Nt.Ins, Sn.Gen.code(Sl.Code.gen(o, env, k, m)), Sl.Ins.stuck(), stuck.code(o, env, k, m, K.and.l(Sl.Code.is_stuck(o), Sl.Code.is_without(l, d, b, j, r), t))) : {Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(d, env, k, m)), ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, _, ls, Ss.Here.state(h), fs) : Nt.Res}
  without.run(l, d, b, j, r, env, k, m, n, ls, h, fs, w, i1, Np.name.eq(i1, j, q), named,
    (%Equal.sym(Nt.Exp, Sl.Atom.exp(env, b), ea, eb) : {Nt.State.exp(Ss.Here.state(h), _, ls) == Some{w} : Maybe<&2, Nt.Wd>}; g), K.and.r(Sl.Code.is_stuck(o), Sl.Code.is_without(l, d, b, j, r), t))

# for a constructor of the name i1
def arm.view(+v: Fl.Val, +i1: List<&2, Word(8n)>, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +j: List<&2, Word(8n)>, +r: Nat, +c: Fl.Code, +o: Fl.Code, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +big: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(Vf.Tree.room(Sl.Tree.of(j, r)), room)), +live: Ss.Here.live(x, h), +ge: Ss.T(Re.Val.is_good(e, Re.Place.held{})), +ea: Nt.Exp, +b: Fl.Atom, +eb: {Sl.Atom.exp(env, b) == ea : Nt.Exp}, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +holds: Se.Exp.holds(ea, Re.Tree.of(v), ls, h), +g: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{Sv.Val.word(v, a)} : Maybe<&2, Nt.Wd>}, +hw: Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, a)), +name: {Sv.View.label(Fl.Val.view(v)) == Some{i1} : Maybe<&2, List<&2, Word(8n)>>},
  flow: {Fl.Step.arm(v, j, r, c, o, d, e, fs) == Fl.Step.arm.if(Sd.Name.is_eq(i1, j), r, Val.fields(v), c, o, d, e, fs) : Fl.Step}, ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, c, q), i2: Sn.Sim(x, n, o, Sp.Pt{env, k, m, ls, h, e, fs}), i3: Sn.Sim(x, n, d, Sp.Pt{env, k, m, ls, h, e, fs})) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.arm(v, j, r, c, o, d, e, fs), Nt.Ins.run(n, Sl.Arm.ins(Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(j)), o, d, b, j, r), j, r, Sl.Exp.seen(Sl.Tree.named(j), ea), Sn.Gen.code(Sl.Arm.gen(Sl.Fields.of(Nt.Special.of(j)), Sl.Tree.of(j, r), r, j, ea, m, env, env2 => n2 => Sl.Code.gen(c, env2, k, n2))), Sn.Gen.code(Sl.Code.gen(o, env, k, m)), Sn.Gen.code(Sl.Code.gen(d, env, k, m))), ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  +us = Val.fields(v)
  +b1 = Sd.Name.is_eq(i1, j)
  +b2 = Nat.is_eq(r, Fl.Val.length(us))
  %Equal.sym(Fl.Step, Fl.Step.arm(v, j, r, c, o, d, e, fs), Arm.step(b1, b2, us, c, o, d, e, fs), Equal.trans(Fl.Step, Fl.Step.arm(v, j, r, c, o, d, e, fs), Fl.Step.arm.if(b1, r, us, c, o, d, e, fs), Arm.step(b1, b2, us, c, o, d, e, fs), flow, arm.if(b1, b2, r, us, c, o, d, e, fs, {==}))) : Ss.Ends(x, Sn.Code.steps(x), 1n, n, _, Nt.Ins.run(n, Sl.Arm.ins(Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(j)), o, d, b, j, r), j, r, Sl.Exp.seen(Sl.Tree.named(j), ea), Sn.Gen.code(Sl.Arm.gen(Sl.Fields.of(Nt.Special.of(j)), Sl.Tree.of(j, r), r, j, ea, m, env, env2 => n2 => Sl.Code.gen(c, env2, k, n2))), Sn.Gen.code(Sl.Code.gen(o, env, k, m)), Sn.Gen.code(Sl.Code.gen(d, env, k, m))), ls, Ss.Here.state(h), Ss.Fix.fs(x)))
  arm.run(Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(j)), o, d, b, j, r), b1, b2, x, n, us, c, o, d, e, fs, j, r, Sl.Exp.seen(Sl.Tree.named(j), ea), ls, h, Sk.Seen(Sl.Tree.named(j), Sv.Val.word(v, a)), Sk.seen.exp(Sl.Tree.named(j), h, ea, ls, Sv.Val.word(v, a), g, Sk.known(v, a, term)),
    (%name : {Nt.Test.run(Nt.Test.ctor{j}, Sk.Seen(Sl.Tree.named(j), Sv.Val.word(v, a)), Nt.Wd.none{}) == Some{Nt.Label.is(_, j)} : Maybe<&2, Bool>}; Sk.test.ctor(v, j, a, term)),
    b => count.test(v, i1, j, r, a, term, name, b),
    exact.test(v, i1, j, r, a, term, name),
    Sn.Gen.code(Sl.Arm.gen(Sl.Fields.of(Nt.Special.of(j)), Sl.Tree.of(j, r), r, j, ea, m, env, env2 => n2 => Sl.Code.gen(c, env2, k, n2))), Sn.Gen.code(Sl.Code.gen(o, env, k, m)), Sn.Gen.code(Sl.Code.gen(d, env, k, m)), p => q => z => out.same(Sl.Arm.reach(Sl.Fields.of(Nt.Special.of(j))), o, d, b, j, r, env, k, m, n, ls, h, Ss.Fix.fs(x), Sv.Val.word(v, a), i1, Inr{(v, (a, ({==}, (term, (name, not.false(Nat.is_eq(r, Fl.Val.length(us)), z))))))}, ea, eb, g, p, q),
    p => q => arm.hit(Sl.Fields.of(Nt.Special.of(j)), ea, v, x, fine, n, c, room, env, k, m, ls, h, e, fs, at, live, r, j, big, a, term, good, holds, g, hw,
      (%Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Sv.View.label(Fl.Val.view(v)), Some{i1}, name) : Ss.T(Nt.Label.is(_, j)); p), Equal.sym(Nat, r, Fl.Val.length(us), K.eq.nat(r, Fl.Val.length(us), q)), ge, {==}, ih),
    i2, i3)

def odd.count(+j: List<&2, Word(8n)>, +r: Nat, +i1: List<&2, Word(8n)>, _: Ss.T(Sd.Name.is_eq(i1, j))) -> {Nt.Test.run(Nt.Test.count{j, r}, Sk.Seen(Sl.Tree.named(j), Nt.Wd.odd{i1}), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}:
  seen.odd(Sl.Tree.named(j), Nt.Test.count{j, r}, i1)

# for a pair of this name that is no constructor
def arm.odd(+i1: List<&2, Word(8n)>, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +j: List<&2, Word(8n)>, +r: Nat, +c: Fl.Code, +o: Fl.Code, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +live: Ss.Here.live(x, h), +ge: Ss.T(Re.Val.is_good(e, Re.Place.held{})), +ea: Nt.Exp, +b: Fl.Atom, +eb: {Sl.Atom.exp(env, b) == ea : Nt.Exp}, +a: Sv.Ad, +g: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{Nt.Wd.odd{i1}} : Maybe<&2, Nt.Wd>}, i2: Sn.Sim(x, n, o, Sp.Pt{env, k, m, ls, h, e, fs}), i3: Sn.Sim(x, n, d, Sp.Pt{env, k, m, ls, h, e, fs})) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.arm(Fl.Val.odd{i1}, j, r, c, o, d, e, fs), Nt.Ins.run(n, Sl.Arm.ins(Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(j)), o, d, b, j, r), j, r, Sl.Exp.seen(Sl.Tree.named(j), ea), Sn.Gen.code(Sl.Arm.gen(Sl.Fields.of(Nt.Special.of(j)), Sl.Tree.of(j, r), r, j, ea, m, env, env2 => n2 => Sl.Code.gen(c, env2, k, n2))), Sn.Gen.code(Sl.Code.gen(o, env, k, m)), Sn.Gen.code(Sl.Code.gen(d, env, k, m))), ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  +us = {Fl.Val.nil{} : Fl.Val}
  +b1 = Sd.Name.is_eq(i1, j)
  +b2 = {False{} : Bool}
  %Equal.sym(Fl.Step, Fl.Step.pick(b1, o, d, e, fs), Arm.step(b1, b2, us, c, o, d, e, fs), pick.arm(b1, us, c, o, d, e, fs)) : Ss.Ends(x, Sn.Code.steps(x), 1n, n, _, Nt.Ins.run(n, Sl.Arm.ins(Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(j)), o, d, b, j, r), j, r, Sl.Exp.seen(Sl.Tree.named(j), ea), Sn.Gen.code(Sl.Arm.gen(Sl.Fields.of(Nt.Special.of(j)), Sl.Tree.of(j, r), r, j, ea, m, env, env2 => n2 => Sl.Code.gen(c, env2, k, n2))), Sn.Gen.code(Sl.Code.gen(o, env, k, m)), Sn.Gen.code(Sl.Code.gen(d, env, k, m))), ls, Ss.Here.state(h), Ss.Fix.fs(x)))
  arm.run(Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(j)), o, d, b, j, r), b1, b2, x, n, us, c, o, d, e, fs, j, r, Sl.Exp.seen(Sl.Tree.named(j), ea), ls, h, Sk.Seen(Sl.Tree.named(j), Nt.Wd.odd{i1}), Sk.seen.exp(Sl.Tree.named(j), h, ea, ls, Nt.Wd.odd{i1}, g, {==}), seen.odd(Sl.Tree.named(j), Nt.Test.ctor{j}, i1), b => odd.count(j, r, i1, b),
    (%Equal.sym(Bool, Bool.and(b1, False{}), False{}, K.and.f(b1)) : {Nt.Test.run(Nt.Test.exact{j, r}, Sk.Seen(Sl.Tree.named(j), Nt.Wd.odd{i1}), Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; seen.odd(Sl.Tree.named(j), Nt.Test.exact{j, r}, i1)),
    Sn.Gen.code(Sl.Arm.gen(Sl.Fields.of(Nt.Special.of(j)), Sl.Tree.of(j, r), r, j, ea, m, env, env2 => n2 => Sl.Code.gen(c, env2, k, n2))), Sn.Gen.code(Sl.Code.gen(o, env, k, m)), Sn.Gen.code(Sl.Code.gen(d, env, k, m)), p => q => z => out.same(Sl.Arm.reach(Sl.Fields.of(Nt.Special.of(j))), o, d, b, j, r, env, k, m, n, ls, h, Ss.Fix.fs(x), Nt.Wd.odd{i1}, i1, Inl{{==}}, ea, eb, g, p, q),
    p => q => K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, us), fs}}, Nt.Ins.run(n, Sn.Gen.code(Sl.Arm.gen(Sl.Fields.of(Nt.Special.of(j)), Sl.Tree.of(j, r), r, j, ea, m, env, env2 => n2 => Sl.Code.gen(c, env2, k, n2))), ls, Ss.Here.state(h), Ss.Fix.fs(x))), q), i2, i3)

def arm.use(v: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +j: List<&2, Word(8n)>, +r: Nat, +c: Fl.Code, +o: Fl.Code, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +big: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(Vf.Tree.room(Sl.Tree.of(j, r)), room)), +live: Ss.Here.live(x, h), +ge: Ss.T(Re.Val.is_good(e, Re.Place.held{})), +ea: Nt.Exp, +b: Fl.Atom, +eb: {Sl.Atom.exp(env, b) == ea : Nt.Exp}, +a: Sv.Ad, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +holds: Se.Exp.holds(ea, Re.Tree.of(v), ls, h), +g: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{Sv.Val.word(v, a)} : Maybe<&2, Nt.Wd>}, +hw: Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, a)), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, c, q), i2: Sn.Sim(x, n, o, Sp.Pt{env, k, m, ls, h, e, fs}), i3: Sn.Sim(x, n, d, Sp.Pt{env, k, m, ls, h, e, fs})) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.arm(v, j, r, c, o, d, e, fs), Nt.Ins.run(n, Sl.Arm.ins(Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(j)), o, d, b, j, r), j, r, Sl.Exp.seen(Sl.Tree.named(j), ea), Sn.Gen.code(Sl.Arm.gen(Sl.Fields.of(Nt.Special.of(j)), Sl.Tree.of(j, r), r, j, ea, m, env, env2 => n2 => Sl.Code.gen(c, env2, k, n2))), Sn.Gen.code(Sl.Code.gen(o, env, k, m)), Sn.Gen.code(Sl.Code.gen(d, env, k, m))), ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match v:
    case Fl.Val.ctor{+i1, +us}:
      arm.view(Fl.Val.ctor{i1, us}, i1, x, fine, n, j, r, c, o, d, room, env, k, m, ls, h, e, fs, at, big, live, ge, ea, b, eb, a, {==}, good, holds, g, hw, {==}, {==}, ih, i2, i3)
    case Fl.Val.nat{0n}:
      arm.view(Fl.Val.nat{0n}, Nt.Name.zero(), x, fine, n, j, r, c, o, d, room, env, k, m, ls, h, e, fs, at, big, live, ge, ea, b, eb, a, {==}, good, holds, g, hw, {==}, {==}, ih, i2, i3)
    case Fl.Val.nat{1n+(+n1)}:
      arm.view(Fl.Val.nat{1n+n1}, Nt.Name.succ(), x, fine, n, j, r, c, o, d, room, env, k, m, ls, h, e, fs, at, big, live, ge, ea, b, eb, a, {==}, good, holds, g, hw, {==}, {==}, ih, i2, i3)
    case Fl.Val.u32{U32{+w1}}:
      arm.view(Fl.Val.u32{U32{w1}}, Nt.Name.u32(), x, fine, n, j, r, c, o, d, room, env, k, m, ls, h, e, fs, at, big, live, ge, ea, b, eb, a, {==}, good, holds, g, hw, {==}, {==}, ih, i2, i3)
    case Fl.Val.word{0n, +w1}:
      arm.view(Fl.Val.word{0n, w1}, Pg.Program.name.wnil(), x, fine, n, j, r, c, o, d, room, env, k, m, ls, h, e, fs, at, big, live, ge, ea, b, eb, a, {==}, good, holds, g, hw, {==}, {==}, ih, i2, i3)
    case Fl.Val.word{1n+(+n1), WCon{+c1, +w1}}:
      arm.view(Fl.Val.word{1n+n1, WCon{c1, w1}}, Pg.Program.name.wcon(), x, fine, n, j, r, c, o, d, room, env, k, m, ls, h, e, fs, at, big, live, ge, ea, b, eb, a, {==}, good, holds, g, hw, {==}, {==}, ih, i2, i3)
    case Fl.Val.lab{+k1}:
      Inl{(0n, {==})}
    case Fl.Val.rfl{}:
      Inl{(0n, {==})}
    case Fl.Val.opq{}:
      Inl{(0n, {==})}
    case Fl.Val.tup{+q1, +a1, +b1}:
      Inl{(0n, {==})}
    case Fl.Val.odd{+k1}:
      arm.odd(k1, x, fine, n, j, r, c, o, d, room, env, k, m, ls, h, e, fs, at, live, ge, ea, b, eb, a, g, i2, i3)
    case Fl.Val.fun{+f1, +vs1}:
      Inl{(0n, {==})}
    case Fl.Val.exp{+f1, +vs1}:
      Inl{(0n, {==})}
    case Fl.Val.nil{}:
      Inl{(0n, {==})}
    case Fl.Val.con{+a1, +b1}:
      Inl{(0n, {==})}

def at.live(-x: Ss.Fix, -a: Nat, -env: Sl.Env, -k: Nt.Exp, -m: Nat, -ls: List<&2, Nt.Wd>, -h: Ss.Here, -e: Fl.Val, -fs: List<&2, Fl.Frame>, at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, a)) -> Ss.Here.live(x, h):
  match at:
    case Tuple{live, _}:
      live

def at.good(-x: Ss.Fix, -a: Nat, -env: Sl.Env, -k: Nt.Exp, -m: Nat, -ls: List<&2, Nt.Wd>, -h: Ss.Here, -e: Fl.Val, -fs: List<&2, Fl.Frame>, at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, a)) -> Ss.T(Re.Val.is_good(e, Re.Place.held{})):
  match at:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{ge, _}}}}}}:
      ge

def ends.or3(-x: Ss.Fix, -y: Nat, -k: Nat, +n: Nat, -t: Fl.Step, +g: Sl.Gen, +i: Sl.Gen, +l: Sl.Gen, -f: Nt.Ins -> Nt.Ins -> Nt.Ins -> Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>,
  h: Ss.Ends(x, y, k, n, t, Nt.Ins.run(n, f(Sn.Gen.code(g), Sn.Gen.code(i), Sn.Gen.code(l)), ls, s, fs))) -> Ss.Ends(x, y, k, n, t, Nt.Ins.run(n, Sn.Gen.code(Sl.Gen.or3(g, i, l, f)), ls, s, fs)):
  %Equal.sym(Nt.Ins, Sn.Gen.code(Sl.Gen.or3(g, i, l, f)), f(Sn.Gen.code(g), Sn.Gen.code(i), Sn.Gen.code(l)), Sn.code.or3(g, i, l, f)) : Ss.Ends(x, y, k, n, t, Nt.Ins.run(n, _, ls, s, fs))
  h

def arm.given(+v: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Fl.Atom, +j: List<&2, Word(8n)>, +r: Nat, +c: Fl.Code, +o: Fl.Code, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +big: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(Vf.Tree.room(Sl.Tree.of(j, r)), room)), +a: Sv.Ad,
  given: St.Given(Sp.Pt{env, k, m, ls, h, e, fs}, b, v, a), hold: Gc.And(Se.Exp.holds(Sl.Atom.exp(env, b), Re.Tree.of(v), ls, h), Ss.T(Re.Val.is_good(v, Re.Place.value{}))), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, c, q), i2: Sn.Sim(x, n, o, Sp.Pt{env, k, m, ls, h, e, fs}), i3: Sn.Sim(x, n, d, Sp.Pt{env, k, m, ls, h, e, fs})) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.arm(v, j, r, c, o, d, e, fs), Nt.Ins.run(n, Sl.Arm.ins(Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(j)), o, d, b, j, r), j, r, Sl.Exp.seen(Sl.Tree.named(j), Sl.Atom.exp(env, b)), Sn.Gen.code(Sl.Arm.gen(Sl.Fields.of(Nt.Special.of(j)), Sl.Tree.of(j, r), r, j, Sl.Atom.exp(env, b), m, env, env2 => n2 => Sl.Code.gen(c, env2, k, n2))), Sn.Gen.code(Sl.Code.gen(o, env, k, m)), Sn.Gen.code(Sl.Code.gen(d, env, k, m))), ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match given hold:
    case Tuple{good, Tuple{g, hw}} Tuple{holds, _}:
      arm.use(v, x, fine, n, j, r, c, o, d, room, env, k, m, ls, h, e, fs, at, big, at.live(x, room, env, k, m, ls, h, e, fs, at), at.good(x, room, env, k, m, ls, h, e, fs, at), Sl.Atom.exp(env, b), b, {==}, a, good, holds, g, hw, ih, i2, i3)

def sim.arm(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Fl.Atom, +j: List<&2, Word(8n)>, +r: Nat, +c: Fl.Code, +o: Fl.Code, +d: Fl.Code, +room: Nat, p: Sp.Pt, +at: Sp.At(x, p, room), +big: Sp.At(x, p, Nat.add(Vf.Tree.room(Sl.Tree.of(j, r)), room)), +fits: Ss.T(Fl.Atom.fits(b)), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, c, q), i2: Sn.Sim(x, n, o, p), i3: Sn.Sim(x, n, d, p)) ->
  Sn.Sim(x, n, Fl.Code.arm{b, j, r, c, o, d}, p):
  match p:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs}:
      +s = {Fl.State{Fl.Code.arm{b, j, r, c, o, d}, e, fs} : Fl.State}
      +ea = Sl.Atom.exp(env, b)
      ends.or3(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Sl.Arm.gen(Sl.Fields.of(Nt.Special.of(j)), Sl.Tree.of(j, r), r, j, ea, m, env, env2 => n2 => Sl.Code.gen(c, env2, k, n2)), Sl.Code.gen(o, env, k, m), Sl.Code.gen(d, env, k, m), ch => co => cm => Sl.Arm.ins(Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(j)), o, d, b, j, r), j, r, Sl.Exp.seen(Sl.Tree.named(j), ea), ch, co, cm), ls, Ss.Here.state(h), Ss.Fix.fs(x),
        St.with.any(x, fine, Sn.Code.steps(x), 1n, n, Sp.Pt{env, k, m, ls, h, e, fs}, room, at, b, fits, s, v => Fl.Step.arm(v, j, r, c, o, d, e, fs), Nt.Ins.run(n, Sl.Arm.ins(Sl.Arm.is_exact(Sl.Fields.of(Nt.Special.of(j)), o, d, b, j, r), j, r, Sl.Exp.seen(Sl.Tree.named(j), ea), Sn.Gen.code(Sl.Arm.gen(Sl.Fields.of(Nt.Special.of(j)), Sl.Tree.of(j, r), r, j, ea, m, env, env2 => n2 => Sl.Code.gen(c, env2, k, n2))), Sn.Gen.code(Sl.Code.gen(o, env, k, m)), Sn.Gen.code(Sl.Code.gen(d, env, k, m))), ls, Ss.Here.state(h), Ss.Fix.fs(x)),
          Sn.any.step(Fl.Atom.val(e, b), Ss.Fix.bs(x), s, v => Fl.Step.arm(v, j, r, c, o, d, e, fs), {==}, {==}),
          +v => +a => +ev => given => arm.given(v, x, fine, n, b, j, r, c, o, d, room, env, k, m, ls, h, e, fs, at, big, a, given, Sn.atom.holds(b, Sp.Pt{env, k, m, ls, h, e, fs}, x, room, at, fits, v, ev), ih, i2, i3)))
