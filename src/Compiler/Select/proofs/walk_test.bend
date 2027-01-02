# selection: the tests of a function of arrays
# ============================================
#
# When the test says that an array is flat and has the element i, the numbers are those that Flow
# needs to go down to this element.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ./walk_row.bend as Rw
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_val.bend as Sv
import ./sim_node.bend as Nd
import ./sim_make.bend as Mk
import ../../Runtime/proofs/arr_hold.bend as Ah
import ../../Runtime/proofs/arr_spec.bend as A

def None1() -> Maybe<&2, Nt.Wd>:
  Some{Nt.Wd.none{}}

def Nil1() -> Maybe<&2, Nt.Wd>:
  Some{Nt.Wd.nil{}}

# Values
# ------

def Is.nat(+v: Fl.Val) -> Data:
  Hp.Ex(Nat, u => {v == Fl.Val.nat{u} : Fl.Val})

def nat.of(v: Fl.Val, h: {Fl.Val.is_num(Nt.Num.nat{}, v) == True{} : Bool}) -> Is.nat(v):
  match v:
    case Fl.Val.nat{+u}:
      (u, {==})
    case Fl.Val.lab{_}:
      K.ff(Is.nat(v), h)
    case Fl.Val.rfl{}:
      K.ff(Is.nat(v), h)
    case Fl.Val.opq{}:
      K.ff(Is.nat(v), h)
    case Fl.Val.tup{_, _, _}:
      K.ff(Is.nat(v), h)
    case Fl.Val.ctor{_, _}:
      K.ff(Is.nat(v), h)
    case Fl.Val.u32{_}:
      K.ff(Is.nat(v), h)
    case Fl.Val.word{_, _}:
      K.ff(Is.nat(v), h)
    case Fl.Val.odd{_}:
      K.ff(Is.nat(v), h)
    case Fl.Val.fun{_, _}:
      K.ff(Is.nat(v), h)
    case Fl.Val.exp{_, _}:
      K.ff(Is.nat(v), h)
    case Fl.Val.nil{}:
      K.ff(Is.nat(v), h)
    case Fl.Val.con{_, +b}:
      K.ff(Is.nat(v), h)

# The test
# --------

def When(+t: Maybe<&2, Bool>, +r: Maybe<&2, Nt.Wd>) -> Maybe<&2, Nt.Wd>:
  Nt.Exp.if.run(t, r, Nil1())

def T1(+o: Nt.Test, +w: Nt.Wd) -> Maybe<&2, Bool>:
  Nt.Exp.test.run(o, Some{w}, None1())

def T2(+r: Nt.Rel, +w: Nt.Wd, +y: Maybe<&2, Nt.Wd>) -> Maybe<&2, Bool>:
  Nt.Exp.test.run(Nt.Test.rel{r}, Some{w}, y)

# r is what q gives when P is so, else it is nil
def Says(+r: Maybe<&2, Nt.Wd>, +q: Maybe<&2, Nt.Wd>, -P: Data) -> Data:
  Gc.Alt({r == Nil1() : Maybe<&2, Nt.Wd>}, K.P2(P, {r == q : Maybe<&2, Nt.Wd>}))

def when(b: Bool, +t: Maybe<&2, Bool>, +r: Maybe<&2, Nt.Wd>, +q: Maybe<&2, Nt.Wd>, -P: Data, e: {t == Some{b} : Maybe<&2, Bool>}, go: {b == True{} : Bool} -> Says(r, q, P)) -> Says(When(t, r), q, P):
  match b:
    case True{}:
      %Equal.sym(Maybe<&2, Bool>, t, Some{b}, e) : Says(When(_, r), q, P)
      go({==})
    case False{}:
      %Equal.sym(Maybe<&2, Bool>, t, Some{b}, e) : Says(When(_, r), q, P)
      Inl{{==}}

def pick(b: Bool, +t: Maybe<&2, Bool>, +r1: Maybe<&2, Nt.Wd>, +r2: Maybe<&2, Nt.Wd>, +q: Maybe<&2, Nt.Wd>, -P: Data, e: {t == Some{b} : Maybe<&2, Bool>}, go: {b == True{} : Bool} -> Says(r1, q, P), no: {b == False{} : Bool} -> Says(r2, q, P)) -> Says(Nt.Exp.if.run(t, r1, r2), q, P):
  match b:
    case True{}:
      %Equal.sym(Maybe<&2, Bool>, t, Some{b}, e) : Says(Nt.Exp.if.run(_, r1, r2), q, P)
      go({==})
    case False{}:
      %Equal.sym(Maybe<&2, Bool>, t, Some{b}, e) : Says(Nt.Exp.if.run(_, r1, r2), q, P)
      no({==})

# Numbers
# -------

# the word of a U32
def Wu(+u: U32) -> Nt.Wd:
  Sl.Wd.of(Fl.Val.u32{u})

def u32.word(u: U32, +b: Sv.Ad) -> {Sv.Val.word(Fl.Val.u32{u}, b) == Wu(u) : Nt.Wd}:
  match u:
    case U32{_}:
      {==}

# What the test says
# ------------------

def when.no(+t: Maybe<&2, Bool>, +r: Maybe<&2, Nt.Wd>, no: {t == Some{False{}} : Maybe<&2, Bool>}) -> {When(t, r) == Nil1() : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Maybe<&2, Bool>, t, Some{False{}}, no) : {When(_, r) == Nil1() : Maybe<&2, Nt.Wd>}
  {==}

# the word of a value
def Vs(+w: Nt.Wd) -> Data:
  {Nt.Wd.sort(w) == Nt.Sort.value{} : Nt.Sort}

# Expressions
# -----------

# The value that goes in the array
# --------------------------------

# v and its word w can be an element: a scalar, or a pointer to a cell
def Kept(+v: Fl.Val, +w: Nt.Wd) -> Data:
  K.P2(Ss.T(Fl.Val.is_data(v)), K.P2({Nt.Wd.is_data(w) == True{} : Bool}, Gc.Alt({A.Wd.is_scalar(w) == True{} : Bool}, Rw.Is.ptr(w))))

def Keep(+w: Nt.Wd, +r: Maybe<&2, Nt.Wd>) -> Maybe<&2, Nt.Wd>:
  When(T1(Nt.Test.data{}, w), Nt.Exp.if.run(T1(Nt.Test.arr{}, w), Nil1(), r))

def kind.ptr(t: Sl.Tree, f: Bool, +c: Nt.Cell, +d: Bool, +a: Nat, +s: Nat, +j: Nat, +u: Bool, h: {Gc.Wd.is_arr(Sv.Ad.word(t, Sv.Ad{a, s, j, f, u}, Nt.Wd.ptr{c, d, a, u})) == False{} : Bool}) -> Rw.Is.ptr(Sv.Ad.word(t, Sv.Ad{a, s, j, f, u}, Nt.Wd.ptr{c, d, a, u})):
  match t f:
    case Sl.Tree.none{} +g:
      (c, (d, (a, (u, {==}))))
    case Sl.Tree.leaf{} True{}:
      K.ft(Rw.Is.ptr(Nt.Wd.arr{a, s, 0n, u}), h)
    case Sl.Tree.node{} True{}:
      K.ft(Rw.Is.ptr(Nt.Wd.arr{a, s, 1n+j, u}), h)
    case Sl.Tree.leaf{} False{}:
      (c, (d, (a, (u, {==}))))
    case Sl.Tree.node{} False{}:
      (c, (d, (a, (u, {==}))))

def cell.ptr(t: Nt.Cell, +d: Bool, p: Sv.Ad, h: {Gc.Wd.is_arr(Sv.Cell.word(t, d, p)) == False{} : Bool}) -> Rw.Is.ptr(Sv.Cell.word(t, d, p)):
  match t p:
    case Nt.Cell.ctor{+k, +n} Sv.Ad{+a, +s, +j, +f, +u}:
      kind.ptr(Sl.Tree.if(d, Sl.Tree.of(k, n)), f, t, d, a, s, j, u, h)
    case Nt.Cell.con{} Sv.Ad{+a, _, _, _, +u}:
      (t, (d, (a, (u, {==}))))
    case Nt.Cell.pair{+q} Sv.Ad{+a, _, _, _, +u}:
      (t, (d, (a, (u, {==}))))
    case Nt.Cell.fun{} Sv.Ad{+a, _, _, _, +u}:
      (t, (d, (a, (u, {==}))))
    case Nt.Cell.exp{} Sv.Ad{+a, _, _, _, +u}:
      (t, (d, (a, (u, {==}))))
    case Nt.Cell.frame{} Sv.Ad{+a, _, _, _, +u}:
      (t, (d, (a, (u, {==}))))

# the same for the word of a value
def scalar.is(+w: Nt.Wd, d: {Nt.Wd.is_data(w) == True{} : Bool}, p: {Gc.Wd.is_plain(w) == True{} : Bool}, n: {Gc.Wd.is_arr(w) == False{} : Bool}) -> {A.Wd.is_scalar(w) == True{} : Bool}:
  K.and.i(Nt.Wd.is_data(w), Gc.Wd.is_plain(w) && Bool.not(Gc.Wd.is_arr(w)), d, K.and.i(Gc.Wd.is_plain(w), Bool.not(Gc.Wd.is_arr(w)), p, (%Equal.sym(Bool, Gc.Wd.is_arr(w), False{}, n) : {Bool.not(_) == True{} : Bool}; {==})))

def leaf.scalar.of(-m: List<&2, Nt.Wd>, -new: List<&2, Gc.Spot>, -old: List<&2, Gc.Spot>, -u: Nt.Wd, +w: Nt.Wd, h: Gc.Holds(Gc.Tree.leaf{u}, m, new, old, w), d: {Nt.Wd.is_data(w) == True{} : Bool}, n: {Gc.Wd.is_arr(w) == False{} : Bool}) -> {A.Wd.is_scalar(w) == True{} : Bool}:
  (_, p) = h
  scalar.is(w, d, p, n)

def leaf.scalar(h: Ss.Here, +u: Nt.Wd, +w: Nt.Wd, +holds: Ss.Here.holds(h, Gc.Tree.leaf{u}, w), +d: {Nt.Wd.is_data(w) == True{} : Bool}, +n: {Gc.Wd.is_arr(w) == False{} : Bool}) -> {A.Wd.is_scalar(w) == True{} : Bool}:
  match h:
    case Ss.Here{+m, _, _, +new, +old}:
      leaf.scalar.of(m, new, old, u, w, Ah.leaf(u, m, new, old, w, holds), d, n)

def tree.shape(z: Gc.Tree, h: Ss.Here, +w: Nt.Wd, +holds: Ss.Here.holds(h, z, w), +p: Sv.Ad, +e: {w == Sv.Tree.word(z, p) : Nt.Wd}, +whole: Ss.T(Nd.Is.whole(z)), +d: {Nt.Wd.is_data(w) == True{} : Bool}, +n: {Gc.Wd.is_arr(w) == False{} : Bool}) -> Gc.Alt({A.Wd.is_scalar(w) == True{} : Bool}, Rw.Is.ptr(w)):
  match z:
    case Gc.Tree.leaf{+u}:
      Inl{leaf.scalar(h, u, w, holds, d, n)}
    case Gc.Tree.cell{+t, +b, _}:
      Inr{(%Equal.sym(Nt.Wd, w, Sv.Cell.word(t, b, p), e) : Rw.Is.ptr(_); cell.ptr(t, b, p, (%e : {Gc.Wd.is_arr(_) == False{} : Bool}; n)))}
    case Gc.Tree.nil{}:
      K.ff(Gc.Alt({A.Wd.is_scalar(w) == True{} : Bool}, Rw.Is.ptr(w)), whole)
    case Gc.Tree.con{_, _}:
      K.ff(Gc.Alt({A.Wd.is_scalar(w) == True{} : Bool}, Rw.Is.ptr(w)), whole)

def test.arr(w: Nt.Wd, h: {Nt.Wd.is_data(w) == True{} : Bool}) -> {T1(Nt.Test.arr{}, w) == Some{Gc.Wd.is_arr(w)} : Maybe<&2, Bool>}:
  match w:
    case Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.none{}:
      K.ff({T1(Nt.Test.arr{}, w) == Some{Gc.Wd.is_arr(w)} : Maybe<&2, Bool>}, h)
    case Nt.Wd.hdr{_, _}:
      K.ff({T1(Nt.Test.arr{}, w) == Some{Gc.Wd.is_arr(w)} : Maybe<&2, Bool>}, h)
    case Nt.Wd.fwd{_}:
      K.ff({T1(Nt.Test.arr{}, w) == Some{Gc.Wd.is_arr(w)} : Maybe<&2, Bool>}, h)
    case Nt.Wd.adr{_}:
      K.ff({T1(Nt.Test.arr{}, w) == Some{Gc.Wd.is_arr(w)} : Maybe<&2, Bool>}, h)
    case Nt.Wd.num{_}:
      K.ff({T1(Nt.Test.arr{}, w) == Some{Gc.Wd.is_arr(w)} : Maybe<&2, Bool>}, h)
    case Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.flat{_, _}:
      K.ff({T1(Nt.Test.arr{}, w) == Some{Gc.Wd.is_arr(w)} : Maybe<&2, Bool>}, h)
    case Nt.Wd.slot{_, _}:
      K.ff({T1(Nt.Test.arr{}, w) == Some{Gc.Wd.is_arr(w)} : Maybe<&2, Bool>}, h)
    case Nt.Wd.raw{_}:
      K.ff({T1(Nt.Test.arr{}, w) == Some{Gc.Wd.is_arr(w)} : Maybe<&2, Bool>}, h)

def run.inj(ok: Bool, +a: Bool, +b: Bool, e: {Nt.Test.run.if(ok, Some{a}) == Some{b} : Maybe<&2, Bool>}) -> {a == b : Bool}:
  match ok:
    case True{}:
      K.some.inj(Bool, a, b, e)
    case False{}:
      K.none.some(Bool, {a == b : Bool}, b, e)

def data.word(+w: Nt.Wd, +b: Bool, e: {T1(Nt.Test.data{}, w) == Some{b} : Maybe<&2, Bool>}, d: {b == True{} : Bool}) -> {Nt.Wd.is_data(w) == True{} : Bool}:
  Equal.trans(Bool, Nt.Wd.is_data(w), b, True{}, run.inj(Nt.Test.is_ok(Nt.Test.data{}, Nt.Wd.sort(w)), Nt.Wd.is_data(w), b, e), d)

def keep(+v: Fl.Val, +w: Nt.Wd, +h: Ss.Here, +a: Sv.Ad, +ew: {w == Sv.Val.word(v, a) : Nt.Wd}, +holds: Ss.Here.holds(h, Re.Tree.of(v), w), +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +r: Maybe<&2, Nt.Wd>) -> Says(Keep(w, r), r, Kept(v, w)):
  +ed = {(%Equal.sym(Nt.Wd, w, Sv.Val.word(v, a), ew) : {T1(Nt.Test.data{}, _) == Some{Fl.Val.is_data(v)} : Maybe<&2, Bool>}; Sv.test.data(v, a, term, good)) : {T1(Nt.Test.data{}, w) == Some{Fl.Val.is_data(v)} : Maybe<&2, Bool>}}
  when(Fl.Val.is_data(v), T1(Nt.Test.data{}, w), Nt.Exp.if.run(T1(Nt.Test.arr{}, w), Nil1(), r), r, Kept(v, w), ed, +d =>
    pick(Gc.Wd.is_arr(w), T1(Nt.Test.arr{}, w), Nil1(), r, r, Kept(v, w), test.arr(w, data.word(w, Fl.Val.is_data(v), ed, d)), _ => Inl{{==}}, n =>
      Inr{((d, (data.word(w, Fl.Val.is_data(v), ed, d), tree.shape(Re.Tree.of(v), h, w, holds, a, ew, Mk.tree.whole(v), data.word(w, Fl.Val.is_data(v), ed, d), n))), {==})}))

def kept.exp(h: Ss.Here, +a: Nt.Exp, +x: Nt.Exp, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, +ga: {Nt.State.exp(Ss.Here.state(h), a, ls) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Nt.State.exp(Ss.Here.state(h), Sl.Exp.kept(a, x), ls) == Keep(w, Nt.State.exp(Ss.Here.state(h), x, ls)) : Maybe<&2, Nt.Wd>}:
  match h:
    case Ss.Here{+m, +r, +g, +new, +old}:
      +st = Ss.Here.state(h)
      +mx = {Nt.State.exp(st, x, ls) : Maybe<&2, Nt.Wd>}
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(st, a, ls), Some{w}, ga) : {When(Nt.Exp.test.run(Nt.Test.data{}, _, None1()), Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.arr{}, _, None1()), Nil1(), mx)) == Keep(w, mx) : Maybe<&2, Nt.Wd>}
      {==}

# Values from their words
# -----------------------

def number.no(v: Fl.Val, h: {Fl.Val.is_term(v) == False{} : Bool}) -> {Fl.Val.number(v) == None{} : Maybe<&2, Nt.Number>}:
  match v:
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.nat{_}:
      K.ft({Fl.Val.number(v) == None{} : Maybe<&2, Nt.Number>}, h)
    case Fl.Val.word{_, _}:
      K.ft({Fl.Val.number(v) == None{} : Maybe<&2, Nt.Number>}, h)
    case Fl.Val.u32{_}:
      K.ft({Fl.Val.number(v) == None{} : Maybe<&2, Nt.Number>}, h)
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+a, _}:
      {==}

# the word of a value
def whole.vs(w: Nt.Wd, whole: Ss.T(Nd.Wd.is_whole(w))) -> Vs(w):
  match w:
    case Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.none{}:
      K.ff(Vs(w), whole)
    case Nt.Wd.hdr{_, _}:
      K.ff(Vs(w), whole)
    case Nt.Wd.fwd{_}:
      K.ff(Vs(w), whole)
    case Nt.Wd.adr{_}:
      K.ff(Vs(w), whole)
    case Nt.Wd.num{_}:
      K.ff(Vs(w), whole)
    case Nt.Wd.arr{_, _, _, _}:
      K.ff(Vs(w), whole)
    case Nt.Wd.flat{_, _}:
      K.ff(Vs(w), whole)
    case Nt.Wd.slot{_, _}:
      K.ff(Vs(w), whole)
    case Nt.Wd.raw{_}:
      K.ff(Vs(w), whole)

def kind.vs(t: Sl.Tree, f: Bool, +c: Nt.Cell, +d: Bool, +a: Nat, +s: Nat, +j: Nat, +u: Bool) -> Vs(Sv.Ad.word(t, Sv.Ad{a, s, j, f, u}, Nt.Wd.ptr{c, d, a, u})):
  match t f:
    case Sl.Tree.none{} +g:
      {==}
    case Sl.Tree.leaf{} True{}:
      {==}
    case Sl.Tree.node{} True{}:
      {==}
    case Sl.Tree.leaf{} False{}:
      {==}
    case Sl.Tree.node{} False{}:
      {==}

def cell.vs(t: Nt.Cell, +d: Bool, p: Sv.Ad) -> Vs(Sv.Cell.word(t, d, p)):
  match t p:
    case Nt.Cell.ctor{+k, +n} Sv.Ad{+a, +s, +j, +f, +u}:
      kind.vs(Sl.Tree.if(d, Sl.Tree.of(k, n)), f, t, d, a, s, j, u)
    case Nt.Cell.con{} Sv.Ad{_, _, _, _, _}:
      {==}
    case Nt.Cell.pair{_} Sv.Ad{_, _, _, _, _}:
      {==}
    case Nt.Cell.fun{} Sv.Ad{_, _, _, _, _}:
      {==}
    case Nt.Cell.exp{} Sv.Ad{_, _, _, _, _}:
      {==}
    case Nt.Cell.frame{} Sv.Ad{_, _, _, _, _}:
      {==}

def tree.vs(z: Gc.Tree, +p: Sv.Ad, whole: Ss.T(Nd.Is.whole(z))) -> Vs(Sv.Tree.word(z, p)):
  match z:
    case Gc.Tree.leaf{+w}:
      whole.vs(w, whole)
    case Gc.Tree.cell{+t, +d, _}:
      cell.vs(t, d, p)
    case Gc.Tree.nil{}:
      K.ff(Vs(Sv.Tree.word(z, p)), whole)
    case Gc.Tree.con{_, _}:
      K.ff(Vs(Sv.Tree.word(z, p)), whole)

def word.vs(+v: Fl.Val, +a: Sv.Ad) -> Vs(Sv.Val.word(v, a)):
  tree.vs(Re.Tree.of(v), a, Mk.tree.whole(v))
