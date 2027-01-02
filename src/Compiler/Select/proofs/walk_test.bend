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
import ../../../Shared/proofs/split.bend as By

def None1() -> Maybe<&2, Nt.Wd>:
  Some{Nt.Wd.none{}}

def Nil1() -> Maybe<&2, Nt.Wd>:
  Some{Nt.Wd.nil{}}

# Values
# ------

def Is.nat(+v: Fl.Val) -> Data:
  Hp.Ex(Nat, u => {v == Fl.Val.nat{u} : Fl.Val})

def nat.of(v: Fl.Val, h: K.Yes(Fl.Val.is_num(Nt.Num.nat{}, v))) -> Is.nat(v):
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

def when(b: Bool, +t: Maybe<&2, Bool>, +r: Maybe<&2, Nt.Wd>, +q: Maybe<&2, Nt.Wd>, -P: Data, e: {t == Some{b} : Maybe<&2, Bool>}, go: K.Yes(b) -> Says(r, q, P)) -> Says(When(t, r), q, P):
  match b:
    case True{}:
      %Equal.sym(Maybe<&2, Bool>, t, Some{b}, e) : Says(When(_, r), q, P)
      go({==})
    case False{}:
      %Equal.sym(Maybe<&2, Bool>, t, Some{b}, e) : Says(When(_, r), q, P)
      Inl{{==}}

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
  K.P2(K.Yes(Fl.Val.is_data(v)), K.P2(K.Yes(Nt.Wd.is_data(w)), Gc.Alt(K.Yes(A.Wd.is_scalar(w)), Rw.Is.ptr(w))))

def Keep(+w: Nt.Wd, +r: Maybe<&2, Nt.Wd>) -> Maybe<&2, Nt.Wd>:
  When(T1(Nt.Test.data{}, w), Nt.Exp.if.run(T1(Nt.Test.arr{}, w), Nil1(), r))

def cell.ptr(+t: Nt.Cell, +d: Bool, p: Sv.Ad, h: K.No(Gc.Wd.is_arr(Sv.Cell.word(t, d, p)))) -> Rw.Is.ptr(Sv.Cell.word(t, d, p)):
  match t p:
    case Nt.Cell.ctor{+k, +n} Sv.Ad{+a, +s, +j, +f, +u}:
      {\{Sl.Tree.none: g => h2 => (t, (d, (a, (u, {==})))); \{Sl.Tree.leaf: \{True: h2 => K.ft(Rw.Is.ptr(Nt.Wd.arr{a, s, 0n, u}), h2); \{False: h2 => (t, (d, (a, (u, {==})))); \{}}}; \{Sl.Tree.node: \{True: h2 => K.ft(Rw.Is.ptr(Nt.Wd.arr{a, s, 1n+j, u}), h2); \{False: h2 => (t, (d, (a, (u, {==})))); \{}}}; \{}}}} : @t2: Sl.Tree -> @f2: Bool -> @h2: K.No(Gc.Wd.is_arr(Sv.Ad.word(t2, Sv.Ad{a, s, j, f2, u}, Nt.Wd.ptr{t, d, a, u}))) -> Rw.Is.ptr(Sv.Ad.word(t2, Sv.Ad{a, s, j, f2, u}, Nt.Wd.ptr{t, d, a, u}))}(Sl.Tree.if(d, Sl.Tree.of(k, n)), f, h)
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

def test.arr(w: Nt.Wd, h: K.Yes(Nt.Wd.is_data(w))) -> {T1(Nt.Test.arr{}, w) == Some{Gc.Wd.is_arr(w)} : Maybe<&2, Bool>}:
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

def keep(+v: Fl.Val, +w: Nt.Wd, +h: Ss.Here, +a: Sv.Ad, +ew: {w == Sv.Val.word(v, a) : Nt.Wd}, +holds: Ss.holds.of(h, v, w), +term: K.Yes(Fl.Val.is_term(v)), +good: K.Yes(Re.is_good.value(v)), +r: Maybe<&2, Nt.Wd>) -> Says(Keep(w, r), r, Kept(v, w)):
  +t6 = Gc.Wd.is_arr(w)
  +t3 = T1(Nt.Test.arr{}, w)
  +t2 = Fl.Val.is_data(v)
  -t1 = K.Yes(A.Wd.is_scalar(w))
  -t4 = Gc.Alt(t1, Rw.Is.ptr(w))
  +ed = {(%Equal.sym(Nt.Wd, w, Sv.Val.word(v, a), ew) : {T1(Nt.Test.data{}, _) == Some{t2} : Maybe<&2, Bool>}; Sv.test.data(v, a, term, good)) : {T1(Nt.Test.data{}, w) == Some{t2} : Maybe<&2, Bool>}}
  when(t2, T1(Nt.Test.data{}, w), Nt.Exp.if.run(t3, Nil1(), r), r, Kept(v, w), ed, +d =>
    (+t5 = {(%d : {Nt.Wd.is_data(w) == _ : Bool}; run.inj(Nt.Test.is_ok(Nt.Test.data{}, Nt.Wd.sort(w)), Nt.Wd.is_data(w), t2, ed)) : K.Yes(Nt.Wd.is_data(w))}; By.bool(t6, b => @e: {t3 == Some{b} : Maybe<&2, Bool>} -> @go: (K.Yes(b) -> Says(Nil1(), r, Kept(v, w))) -> @no: (K.No(b) -> Says(r, r, Kept(v, w))) -> Says(Nt.Exp.if.run(t3, Nil1(), r), r, Kept(v, w)), e => go => no => (%Equal.sym(Maybe<&2, Bool>, t3, Some{True{}}, e) : Says(Nt.Exp.if.run(_, Nil1(), r), r, Kept(v, w)); go({==})), e => go => no => (%Equal.sym(Maybe<&2, Bool>, t3, Some{False{}}, e) : Says(Nt.Exp.if.run(_, Nil1(), r), r, Kept(v, w)); no({==})))(test.arr(w, t5))(_ => Inl{{==}})(+n => Inr{((d, (t5, {\{Gc.Tree.leaf: +u => holds3 => e2 => whole2 => Inl{{\{Ss.Here: +m => _ => _ => +new => +old => holds2 => {\{Tuple: _ => p2 => K.and.i(Nt.Wd.is_data(w), Gc.Wd.is_plain(w) && Bool.not(t6), t5, K.and.i(Gc.Wd.is_plain(w), Bool.not(t6), p2, (%Equal.sym(Bool, t6, False{}, n) : K.Yes(Bool.not(_)); {==}))); \{}} : @h2: Gc.Holds(Gc.Tree.leaf{u}, m, new, old, w) -> t1}(Ah.leaf(u, m, new, old, w, holds2)); \{}} : @h3: Ss.Here -> @+holds2: Ss.Here.holds(h3, Gc.Tree.leaf{u}, w) -> t1}(h, holds3)}; \{Gc.Tree.cell: +t => +b2 => _ => holds3 => +e2 => whole2 => Inr{(%Equal.sym(Nt.Wd, w, Sv.Cell.word(t, b2, a), e2) : Rw.Is.ptr(_); cell.ptr(t, b2, a, (%e2 : K.No(Gc.Wd.is_arr(_)); n)))}; \{Gc.Tree.nil: holds3 => e2 => whole2 => K.ff(t4, whole2); \{Gc.Tree.con: _ => _ => holds3 => e2 => whole2 => K.ff(t4, whole2); \{}}}}} : @z2: Gc.Tree -> @+holds3: Ss.Here.holds(h, z2, w) -> @+e2: {w == Sv.Tree.word(z2, a) : Nt.Wd} -> @+whole2: K.Yes(Nd.Is.whole(z2)) -> t4}(Re.Tree.of(v), holds, ew, Mk.tree.whole(v)))), {==})})))

def kept.exp(h: Ss.Here, +a: Nt.Exp, +x: Nt.Exp, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, +ga: {Ss.exp.state(h, a, ls) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Nt.State.exp(Ss.Here.state(h), Sl.Exp.kept(a, x), ls) == Keep(w, Ss.exp.state(h, x, ls)) : Maybe<&2, Nt.Wd>}:
  match h:
    case Ss.Here{+m, +r, +g, +new, +old}:
      +st = Ss.Here.state(h)
      +mx = {Nt.State.exp(st, x, ls) : Maybe<&2, Nt.Wd>}
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(st, a, ls), Some{w}, ga) : {When(Nt.Exp.test.run(Nt.Test.data{}, _, None1()), Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.arr{}, _, None1()), Nil1(), mx)) == Keep(w, mx) : Maybe<&2, Nt.Wd>}
      {==}

# Values from their words
# -----------------------

def number.no(v: Fl.Val, h: K.No(Fl.Val.is_term(v))) -> {Fl.Val.number(v) == None{} : Maybe<&2, Nt.Number>}:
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

def tree.vs(z: Gc.Tree, +p: Sv.Ad, whole: K.Yes(Nd.Is.whole(z))) -> Vs(Sv.Tree.word(z, p)):
  match z:
    case Gc.Tree.leaf{+w}:
      Rw.whole.value(w, whole)
    case Gc.Tree.cell{+t, +d, _}:
      match t p:
        case Nt.Cell.ctor{+k, +n} Sv.Ad{+a, +s, +j, +f, +u}:
          {\{Sl.Tree.none: g => {==}; \{Sl.Tree.leaf: \{True: {==}; \{False: {==}; \{}}}; \{Sl.Tree.node: \{True: {==}; \{False: {==}; \{}}}; \{}}}} : @t2: Sl.Tree -> @f2: Bool -> Vs(Sv.Ad.word(t2, Sv.Ad{a, s, j, f2, u}, Nt.Wd.ptr{t, d, a, u}))}(Sl.Tree.if(d, Sl.Tree.of(k, n)), f)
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
    case Gc.Tree.nil{}:
      K.ff(Vs(Sv.Tree.word(z, p)), whole)
    case Gc.Tree.con{_, _}:
      K.ff(Vs(Sv.Tree.word(z, p)), whole)
