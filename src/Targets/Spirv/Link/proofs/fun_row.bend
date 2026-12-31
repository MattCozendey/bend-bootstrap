# The functions of a row
# ======================

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Names/proof.bend as Np
import ../../Code/impl.bend as Cd
import ../impl.bend as Lk
import ../relocate.bend as Rl
import ../relocation.bend as Re
import ./cell_table.bend as Ce
import ./cells_row.bend as R
import ./cells_same.bend as Sa
import ./first_slots.bend as S
import ./fit_order.bend as Fo
import ./order.bend as Od
import ./trace.bend as Tc

def Fs() -> Data:
  Od.Fns()

def funs.app(as: R.Cells(), +bs: R.Cells()) -> {Sa.Funs(K.app(Rl.Cell, as, bs)) == Od.Cat(Sa.Funs(as), Sa.Funs(bs)) : Fs()}:
  match as:
    case Nil{}:
      {==}
    case Con{Rl.Cell{_, _, _, Some{+b}}, +rest}:
      Equal.cong(Fs(), Fs(), l => Con{b, l}, Sa.Funs(K.app(Rl.Cell, rest, bs)), Od.Cat(Sa.Funs(rest), Sa.Funs(bs)), funs.app(rest, bs))
    case Con{Rl.Cell{_, _, _, None{}}, +rest}:
      funs.app(rest, bs)

def Sides(+as: R.Cells(), +bs: R.Cells()) -> Fs():
  Od.Cat(Sa.Funs(as), Sa.Funs(bs))

def funs.held(+as: R.Cells(), +bs: R.Cells(), +j: Nat, +w: Nat, +p: Nat, +b: Cd.Body) -> Od.Ord(Sa.Funs(Ce.Mid(as, Tc.Held(j, w, p, b), bs)), Con{b, Sides(as, bs)}):
  %Equal.sym(Fs(), Sa.Funs(Ce.Mid(as, Tc.Held(j, w, p, b), bs)), Od.Cat(Sa.Funs(as), Con{b, Sa.Funs(bs)}), funs.app(as, Con{Tc.Held(j, w, p, b), bs})) : Od.Ord(_, Con{b, Sides(as, bs)})
  Od.sym(Con{b, Sides(as, bs)}, Od.Cat(Sa.Funs(as), Con{b, Sa.Funs(bs)}), Od.move(Sa.Funs(as), b, Sa.Funs(bs)))

def funs.hollow(+as: R.Cells(), +bs: R.Cells(), +j: Nat, +w: Nat, +p: Nat) -> Od.Ord(Sa.Funs(Ce.Mid(as, Tc.Hollow(j, w, p), bs)), Sides(as, bs)):
  Od.of.eq(Sa.Funs(Ce.Mid(as, Tc.Hollow(j, w, p), bs)), Sides(as, bs), funs.app(as, Con{Tc.Hollow(j, w, p), bs}))

# a function in a free cell, or at the end
def ord.fill(+as: R.Cells(), +bs: R.Cells(), +j: Nat, +w: Nat, +p: Nat, +b: Cd.Body, +f: Fs(), +h: Od.Ord(Sa.Funs(Ce.Mid(as, Tc.Hollow(j, w, p), bs)), f)) -> Od.Ord(Sa.Funs(Ce.Mid(as, Tc.Held(j, w, p, b), bs)), Con{b, f}):
  Od.then(Sa.Funs(Ce.Mid(as, Tc.Held(j, w, p, b), bs)), Con{b, Sides(as, bs)}, Con{b, f}, funs.held(as, bs, j, w, p, b),
    Od.cons(b, Sides(as, bs), f, Od.then(Sides(as, bs), Sa.Funs(Ce.Mid(as, Tc.Hollow(j, w, p), bs)), f, Od.sym(Sa.Funs(Ce.Mid(as, Tc.Hollow(j, w, p), bs)), Sides(as, bs), funs.hollow(as, bs, j, w, p)), h)))

def ord.end(+cs: R.Cells(), +j: Nat, +w: Nat, +p: Nat, +b: Cd.Body, +f: Fs(), +h: Od.Ord(Sa.Funs(cs), f)) -> Od.Ord(Sa.Funs(Ce.Mid(cs, Tc.Held(j, w, p, b), Nil{})), Con{b, f}):
  Od.then(Sa.Funs(Ce.Mid(cs, Tc.Held(j, w, p, b), Nil{})), Con{b, Sides(cs, Nil{})}, Con{b, f}, funs.held(cs, Nil{}, j, w, p, b),
    Od.cons(b, Sides(cs, Nil{}), f, (%Equal.sym(Fs(), Sides(cs, Nil{}), Sa.Funs(cs), K.app.nil(Cd.Body, Sa.Funs(cs))) : Od.Ord(_, f); h)))

# without the function that a cell had
def ord.less(+as: R.Cells(), +bs: R.Cells(), +j: Nat, +w: Nat, +p: Nat, +b: Cd.Body, +f: Fs(), +h: Od.Ord(Sa.Funs(Ce.Mid(as, Tc.Held(j, w, p, b), bs)), Con{b, f})) -> Od.Ord(Sides(as, bs), f):
  Od.cancel.one(b, Sides(as, bs), f, Od.then(Con{b, Sides(as, bs)}, Sa.Funs(Ce.Mid(as, Tc.Held(j, w, p, b), bs)), Con{b, f},
    Od.sym(Sa.Funs(Ce.Mid(as, Tc.Held(j, w, p, b), bs)), Con{b, Sides(as, bs)}, funs.held(as, bs, j, w, p, b)), h))

def ord.free(+as: R.Cells(), +bs: R.Cells(), +j: Nat, +w: Nat, +p: Nat, +b: Cd.Body, +f: Fs(), +h: Od.Ord(Sa.Funs(Ce.Mid(as, Tc.Held(j, w, p, b), bs)), Con{b, f})) -> Od.Ord(Sa.Funs(Ce.Mid(as, Tc.Hollow(j, w, p), bs)), f):
  Od.then(Sa.Funs(Ce.Mid(as, Tc.Hollow(j, w, p), bs)), Sides(as, bs), f, funs.hollow(as, bs, j, w, p), ord.less(as, bs, j, w, p, b, f, h))

def ord.again(+as: R.Cells(), +bs: R.Cells(), +j: Nat, +w: Nat, +p: Nat, +o: Cd.Body, +b: Cd.Body, +f: Fs(), +h: Od.Ord(Sa.Funs(Ce.Mid(as, Tc.Held(j, w, p, o), bs)), Con{o, f})) -> Od.Ord(Sa.Funs(Ce.Mid(as, Tc.Held(j, w, p, b), bs)), Con{b, f}):
  Od.then(Sa.Funs(Ce.Mid(as, Tc.Held(j, w, p, b), bs)), Con{b, Sides(as, bs)}, Con{b, f}, funs.held(as, bs, j, w, p, b), Od.cons(b, Sides(as, bs), f, ord.less(as, bs, j, w, p, o, f, h)))

# Where a function is
# -------------------

def Mem(+x: Cd.Body, ys: Fs()) -> Bool:
  match ys:
    case Nil{}:
      False{}
    case Con{y, rest}:
      Bool.or(Od.Body.eq(y, x), Mem(x, rest))

def mem.order(-xs: Fs(), -ys: Fs(), +x: Cd.Body, h: Od.Ord(xs, ys)) -> {Mem(x, xs) == Mem(x, ys) : Bool}:
  match h:
    case Re.Order.same{e}:
      %e : {Mem(x, xs) == Mem(x, _) : Bool}
      {==}
    case Re.Order.keep{+b, +u, +v, left, right, rest}:
      %Equal.sym(Fs(), xs, Con{b, u}, left) : {Mem(x, _) == Mem(x, ys) : Bool}
      %Equal.sym(Fs(), ys, Con{b, v}, right) : {Mem(x, Con{b, u}) == Mem(x, _) : Bool}
      Equal.cong(Bool, Bool, c => Bool.or(Od.Body.eq(b, x), c), Mem(x, u), Mem(x, v), mem.order(u, v, x, rest))
    case Re.Order.swap{+a, +b, +z, left, right}:
      %Equal.sym(Fs(), xs, Con{a, Con{b, z}}, left) : {Mem(x, _) == Mem(x, ys) : Bool}
      %Equal.sym(Fs(), ys, Con{b, Con{a, z}}, right) : {Mem(x, Con{a, Con{b, z}}) == Mem(x, _) : Bool}
      Fo.or.swap(Od.Body.eq(a, x), Od.Body.eq(b, x), Mem(x, z))
    case Re.Order.then{+mid, first, last}:
      Equal.trans(Bool, Mem(x, xs), Mem(x, mid), Mem(x, ys), mem.order(xs, mid, x, first), mem.order(mid, ys, x, last))

def mem.head(+x: Cd.Body, +ys: Fs()) -> {Mem(x, Con{x, ys}) == True{} : Bool}:
  %Equal.sym(Bool, Od.Body.eq(x, x), True{}, Od.body.refl(x)) : {Bool.or(_, Mem(x, ys)) == True{} : Bool}
  {==}

# the function x is in a cell of cs
type At<-x: Cd.Body, -cs: R.Cells()> is Data:
  At{as: R.Cells(), bs: R.Cells(), j: Nat, w: Nat, p: Nat, e: {Ce.Mid(as, Tc.Held(j, w, p, x), bs) == cs : R.Cells()}}

def at.next(-x: Cd.Body, -cs: R.Cells(), +a: Rl.Cell, h: At<x, cs>) -> At<x, Con{a, cs}>:
  match h:
    case At{+as, +bs, +j, +w, +p, e}:
      At{Con{a, as}, bs, j, w, p, Equal.cong(R.Cells(), R.Cells(), l => Con{a, l}, Ce.Mid(as, Tc.Held(j, w, p, x), bs), cs, e)}

def at.if(b: Bool, +x: Cd.Body, +y: Cd.Body, +j: Nat, +w: Nat, +p: Nat, +rest: R.Cells(), +e: {Od.Body.eq(y, x) == b : Bool}, ih: ({Mem(x, Sa.Funs(rest)) == True{} : Bool} -> At<x, rest>),
  h: {Bool.or(b, Mem(x, Sa.Funs(rest))) == True{} : Bool}) -> At<x, Con{Tc.Held(j, w, p, y), rest}>:
  match b:
    case True{}:
      %Equal.sym(Cd.Body, y, x, Od.body.is(y, x, e)) : At<x, Con{Tc.Held(j, w, p, _), rest}>
      At{Nil{}, rest, j, w, p, {==}}
    case False{}:
      at.next(x, rest, Tc.Held(j, w, p, y), ih(h))

def mem.at(cs: R.Cells(), +x: Cd.Body, h: {Mem(x, Sa.Funs(cs)) == True{} : Bool}) -> At<x, cs>:
  match cs:
    case Nil{}:
      K.ff(At<x, Nil{}>, h)
    case Con{Rl.Cell{+j, +w, +p, Some{+y}}, +rest}:
      at.if(Od.Body.eq(y, x), x, y, j, w, p, rest, {==}, a => mem.at(rest, x, a), h)
    case Con{Rl.Cell{+j, +w, +p, None{}}, +rest}:
      at.next(x, rest, Tc.Hollow(j, w, p), mem.at(rest, x, h))

def head.at(+cs: R.Cells(), +x: Cd.Body, +f: Fs(), h: Od.Ord(Sa.Funs(cs), Con{x, f})) -> At<x, cs>:
  mem.at(cs, x, Equal.trans(Bool, Mem(x, Sa.Funs(cs)), Mem(x, Con{x, f}), True{}, mem.order(Sa.Funs(cs), Con{x, f}, x, h), mem.head(x, f)))

# Names
# -----

def cell.none(b: Bool, +k: S.Name(), +y: Cd.Body, +j: Nat, +w: Nat, +p: Nat, +more: Bool, +rest: Tc.Ns(), +e: {Sd.Name.is_eq(Fo.Key(y), k) == b : Bool}, g: {more == False{} : Bool} -> {rest == Nil{} : Tc.Ns()},
  h: {Bool.or(b, more) == False{} : Bool}) -> {K.app(Nat, Tc.Mine(Tc.Held(j, w, p, y), k), rest) == Nil{} : Tc.Ns()}:
  match b:
    case True{}:
      K.ft({K.app(Nat, Tc.Mine(Tc.Held(j, w, p, y), k), rest) == Nil{} : Tc.Ns()}, h)
    case False{}:
      %Equal.sym(Tc.Ns(), Tc.Mine(Tc.Held(j, w, p, y), k), Nil{}, Tc.mine.eq(False{}, k, y, j, w, p, Equal.trans(Bool, Sd.Name.is_eq(k, Fo.Key(y)), Sd.Name.is_eq(Fo.Key(y), k), False{}, Fo.eq.sym(k, Fo.Key(y)), e))) :
        {K.app(Nat, _, rest) == Nil{} : Tc.Ns()}
      g(h)

# a name that no function has, no cell has
def has.none(cs: R.Cells(), +k: S.Name(), h: {Fo.Has(k, Sa.Funs(cs)) == False{} : Bool}) -> {Tc.Those(cs, k) == Nil{} : Tc.Ns()}:
  match cs:
    case Nil{}:
      {==}
    case Con{Rl.Cell{+j, +w, +p, Some{+y}}, +rest}:
      cell.none(Sd.Name.is_eq(Fo.Key(y), k), k, y, j, w, p, Fo.Has(k, Sa.Funs(rest)), Tc.Those(rest, k), {==}, a => has.none(rest, k, a), h)
    case Con{Rl.Cell{+j, +w, +p, None{}}, +rest}:
      has.none(rest, k, h)

def listed.nil(m: Maybe<&2, Nat>, h: {Tc.Listed(m) == Nil{} : Tc.Ns()}) -> {m == None{} : Maybe<&2, Nat>}:
  match m:
    case None{}:
      {==}
    case Some{+j}:
      Tc.cons.nil({Some{j} == None{} : Maybe<&2, Nat>}, j, Nil{}, h)

def absent(+cs: R.Cells(), -cl: Rl.Callers(), +names: R.Names(), +k: S.Name(), tr: Tc.Trace<names, cl, cs>, h: {Fo.Has(k, Sa.Funs(cs)) == False{} : Bool}) -> {Nm.Trie.get(Nat, k, names) == None{} : Maybe<&2, Nat>}:
  listed.nil(Nm.Trie.get(Nat, k, names), Equal.trans(Tc.Ns(), Tc.Listed(Nm.Trie.get(Nat, k, names)), Tc.Those(cs, k), Nil{},
    Equal.sym(Tc.Ns(), Tc.Those(cs, k), Tc.Listed(Nm.Trie.get(Nat, k, names)), Tc.names.are(names, cl, cs, k, tr)), has.none(cs, k, h)))

def has.if(b: Bool, +j: Nat, +more: Bool, +rest: Tc.Ns(), g: {rest == Nil{} : Tc.Ns()} -> {more == False{} : Bool}, h: {K.app(Nat, Tc.When(b, j), rest) == Nil{} : Tc.Ns()}) -> {Bool.or(b, more) == False{} : Bool}:
  match b:
    case True{}:
      Tc.cons.nil({True{} == False{} : Bool}, j, rest, h)
    case False{}:
      g(h)

def cell.has(+b: Bool, +k: S.Name(), +y: Cd.Body, +j: Nat, +w: Nat, +p: Nat, +more: Bool, +rest: Tc.Ns(), +e: {Sd.Name.is_eq(Fo.Key(y), k) == b : Bool}, g: {rest == Nil{} : Tc.Ns()} -> {more == False{} : Bool},
  h: {K.app(Nat, Tc.Mine(Tc.Held(j, w, p, y), k), rest) == Nil{} : Tc.Ns()}) -> {Bool.or(b, more) == False{} : Bool}:
  +mine = Tc.mine.eq(b, k, y, j, w, p, Equal.trans(Bool, Sd.Name.is_eq(k, Fo.Key(y)), Sd.Name.is_eq(Fo.Key(y), k), b, Fo.eq.sym(k, Fo.Key(y)), e))
  has.if(b, j, more, rest, g, (%mine : {K.app(Nat, _, rest) == Nil{} : Tc.Ns()}; h))

def none.has(cs: R.Cells(), +k: S.Name(), h: {Tc.Those(cs, k) == Nil{} : Tc.Ns()}) -> {Fo.Has(k, Sa.Funs(cs)) == False{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{Rl.Cell{+j, +w, +p, Some{+y}}, +rest}:
      cell.has(Sd.Name.is_eq(Fo.Key(y), k), k, y, j, w, p, Fo.Has(k, Sa.Funs(rest)), Tc.Those(rest, k), {==}, a => none.has(rest, k, a), h)
    case Con{Rl.Cell{+j, +w, +p, None{}}, +rest}:
      none.has(rest, k, h)

def has.not(+cs: R.Cells(), -cl: Rl.Callers(), +names: R.Names(), +k: S.Name(), tr: Tc.Trace<names, cl, cs>, h: {Nm.Trie.get(Nat, k, names) == None{} : Maybe<&2, Nat>}) -> {Fo.Has(k, Sa.Funs(cs)) == False{} : Bool}:
  none.has(cs, k, Equal.trans(Tc.Ns(), Tc.Those(cs, k), Tc.Listed(Nm.Trie.get(Nat, k, names)), Nil{}, Tc.names.are(names, cl, cs, k, tr),
    Equal.cong(Maybe<&2, Nat>, Tc.Ns(), m => Tc.Listed(m), Nm.Trie.get(Nat, k, names), None{}, h)))

# no two functions of a row have the same name
def One(xs: Tc.Ns()) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{_, rest}:
      {rest == Nil{} : Tc.Ns()}

def one.listed(m: Maybe<&2, Nat>) -> One(Tc.Listed(m)):
  match m:
    case None{}:
      Unit{}
    case Some{_}:
      {==}

def nil.one(xs: Tc.Ns(), h: {xs == Nil{} : Tc.Ns()}) -> One(xs):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      Tc.cons.nil(One(Con{x, rest}), x, rest, h)

def one.past(xs: Tc.Ns(), +ys: Tc.Ns(), h: One(K.app(Nat, xs, ys))) -> One(ys):
  match xs:
    case Nil{}:
      h
    case Con{+x, +rest}:
      nil.one(ys, K.p2.snd({rest == Nil{} : Tc.Ns()}, {ys == Nil{} : Tc.Ns()}, Tc.nil.both(rest, ys, h)))

def dist.if(+y: Cd.Body, +j: Nat, +w: Nat, +p: Nat, +rest: R.Cells(), one: One(K.app(Nat, Tc.Mine(Tc.Held(j, w, p, y), Fo.Key(y)), Tc.Those(rest, Fo.Key(y))))) -> {Fo.Has(Fo.Key(y), Sa.Funs(rest)) == False{} : Bool}:
  +k = Fo.Key(y)
  none.has(rest, k, (%Tc.mine.eq(True{}, k, y, j, w, p, Np.name.refl(k)) : One(K.app(Nat, _, Tc.Those(rest, k))); one))

def not.f(b: Bool, h: {b == False{} : Bool}) -> {Bool.not(b) == True{} : Bool}:
  match b:
    case True{}:
      K.ft({Bool.not(True{}) == True{} : Bool}, h)
    case False{}:
      {==}

# ds: the cells before
def one.of(+ds: R.Cells(), +cs: R.Cells(), -cl: Rl.Callers(), +names: R.Names(), +tr: Tc.Trace<names, cl, K.app(Rl.Cell, ds, cs)>, +q: S.Name()) -> One(Tc.Those(cs, q)):
  one.past(Tc.Those(ds, q), Tc.Those(cs, q), (%Tc.all.app(ds, cs, q) : One(_);
    (%Equal.sym(Tc.Ns(), Tc.Those(K.app(Rl.Cell, ds, cs), q), Tc.Listed(Nm.Trie.get(Nat, q, names)), Tc.names.are(names, cl, K.app(Rl.Cell, ds, cs), q, tr)) : One(_); one.listed(Nm.Trie.get(Nat, q, names)))))

def tr.next(+ds: R.Cells(), +c: Rl.Cell, +rest: R.Cells(), -cl: Rl.Callers(), -names: R.Names(), tr: Tc.Trace<names, cl, K.app(Rl.Cell, ds, Con{c, rest})>) -> Tc.Trace<names, cl, K.app(Rl.Cell, K.app(Rl.Cell, ds, [c]), rest)>:
  %Equal.sym(R.Cells(), K.app(Rl.Cell, K.app(Rl.Cell, ds, [c]), rest), K.app(Rl.Cell, ds, Con{c, rest}), K.app.assoc(Rl.Cell, ds, [c], rest)) : Tc.Trace<names, cl, _>
  tr

def dist.row(cs: R.Cells(), +ds: R.Cells(), -cl: Rl.Callers(), +names: R.Names(), +tr: Tc.Trace<names, cl, K.app(Rl.Cell, ds, cs)>) -> {Fo.Dist(Sa.Funs(cs)) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{Rl.Cell{+j, +w, +p, Some{+y}}, +rest}:
      +c = Tc.Held(j, w, p, y)
      K.and.i(Bool.not(Fo.Has(Fo.Key(y), Sa.Funs(rest))), Fo.Dist(Sa.Funs(rest)), not.f(Fo.Has(Fo.Key(y), Sa.Funs(rest)), dist.if(y, j, w, p, rest, one.of(ds, Con{c, rest}, cl, names, tr, Fo.Key(y)))),
        dist.row(rest, K.app(Rl.Cell, ds, [c]), cl, names, tr.next(ds, c, rest, cl, names, tr)))
    case Con{Rl.Cell{+j, +w, +p, None{}}, +rest}:
      dist.row(rest, K.app(Rl.Cell, ds, [Tc.Hollow(j, w, p)]), cl, names, tr.next(ds, Tc.Hollow(j, w, p), rest, cl, names, tr))

def row.dist(+cs: R.Cells(), -cl: Rl.Callers(), +names: R.Names(), +tr: Tc.Trace<names, cl, cs>) -> {Fo.Dist(Sa.Funs(cs)) == True{} : Bool}:
  dist.row(cs, Nil{}, cl, names, tr)
