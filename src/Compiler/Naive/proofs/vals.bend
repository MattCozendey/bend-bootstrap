# Naive: lists of values, and the instructions that take and build them
# ====================================================================

import Base
import ../../Code/impl.bend as Cd

# Lists of values
# ---------------

def len(v: Cd.Val) -> Nat:
  match v:
    case Cd.Val.con{_, b}:
      1n+len(b)
    case _:
      0n

def some.is(m: Maybe<&2, Cd.Val>) -> Type:
  match m:
    case Some{_}:
      Unit
    case None{}:
      Empty

def some.no(-G: Type, -v: Cd.Val, e: {None{} == Some{v} : Maybe<&2, Cd.Val>}) -> G:
  Empty.absurd(G, (%Equal.sym(Maybe<&2, Cd.Val>, None{}, Some{v}, e) : some.is(_); Unit{} : Empty))

def some.get(+d: Cd.Val, m: Maybe<&2, Cd.Val>) -> Cd.Val:
  match m:
    case Some{x}:
      x
    case None{}:
      d

def some.eq(+a: Cd.Val, -b: Cd.Val, e: {Some{a} == Some{b} : Maybe<&2, Cd.Val>}) -> {a == b : Cd.Val}:
  Equal.cong(Maybe<&2, Cd.Val>, Cd.Val, m => some.get(a, m), Some{a}, Some{b}, e)

def at.old(X: Cd.Val, i: Nat, +w: Cd.Val, -v: Cd.Val, h: {Cd.Val.at(X, i) == Some{v} : Maybe<&2, Cd.Val>}) ->
  {Cd.Val.at(Cd.Val.snoc(X, w), i) == Some{v} : Maybe<&2, Cd.Val>}:
  match X:
    case Cd.Val.con{+a, +b}:
      match i:
        case 0n:
          h
        case 1n+p:
          at.old(b, p, w, v, h)
    case Cd.Val.lab{_}:
      some.no({Cd.Val.at(Cd.Val.con{w, Cd.Val.nil{}}, i) == Some{v} : Maybe<&2, Cd.Val>}, v, h)
    case Cd.Val.rfl{}:
      some.no({Cd.Val.at(Cd.Val.con{w, Cd.Val.nil{}}, i) == Some{v} : Maybe<&2, Cd.Val>}, v, h)
    case Cd.Val.opq{}:
      some.no({Cd.Val.at(Cd.Val.con{w, Cd.Val.nil{}}, i) == Some{v} : Maybe<&2, Cd.Val>}, v, h)
    case Cd.Val.tup{_, _, _}:
      some.no({Cd.Val.at(Cd.Val.con{w, Cd.Val.nil{}}, i) == Some{v} : Maybe<&2, Cd.Val>}, v, h)
    case Cd.Val.fun{_, _, _}:
      some.no({Cd.Val.at(Cd.Val.con{w, Cd.Val.nil{}}, i) == Some{v} : Maybe<&2, Cd.Val>}, v, h)
    case Cd.Val.exp{_, _}:
      some.no({Cd.Val.at(Cd.Val.con{w, Cd.Val.nil{}}, i) == Some{v} : Maybe<&2, Cd.Val>}, v, h)
    case Cd.Val.pap{_, _, _}:
      some.no({Cd.Val.at(Cd.Val.con{w, Cd.Val.nil{}}, i) == Some{v} : Maybe<&2, Cd.Val>}, v, h)
    case Cd.Val.nil{}:
      some.no({Cd.Val.at(Cd.Val.con{w, Cd.Val.nil{}}, i) == Some{v} : Maybe<&2, Cd.Val>}, v, h)

def at.new(X: Cd.Val, +w: Cd.Val) -> {Cd.Val.at(Cd.Val.snoc(X, w), len(X)) == Some{w} : Maybe<&2, Cd.Val>}:
  match X:
    case Cd.Val.con{_, b}:
      at.new(b, w)
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.nil{}:
      {==}

def len.snoc(X: Cd.Val, +w: Cd.Val) -> {len(Cd.Val.snoc(X, w)) == 1n+len(X) : Nat}:
  match X:
    case Cd.Val.con{_, +b}:
      Equal.cong(Nat, Nat, n => 1n+n, len(Cd.Val.snoc(b, w)), 1n+len(b), len.snoc(b, w))
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.nil{}:
      {==}

# the value of the new level, when the length is known
def at.new2(+X: Cd.Val, +w: Cd.Val, -n: Nat, h: {len(X) == n : Nat}) -> {Cd.Val.at(Cd.Val.snoc(X, w), n) == Some{w} : Maybe<&2, Cd.Val>}:
  %h : {Cd.Val.at(Cd.Val.snoc(X, w), _) == Some{w} : Maybe<&2, Cd.Val>}
  at.new(X, w)

def len.snoc2(+X: Cd.Val, +w: Cd.Val, -n: Nat, h: {len(X) == n : Nat}) -> {len(Cd.Val.snoc(X, w)) == 1n+n : Nat}:
  %h : {len(Cd.Val.snoc(X, w)) == 1n+_ : Nat}
  len.snoc(X, w)

# X with the values W at its end
def snocs(W: List<&2, Cd.Val>, X: Cd.Val) -> Cd.Val:
  match W:
    case Nil{}:
      X
    case Con{w, rest}:
      snocs(rest, Cd.Val.snoc(X, w))

# Y is X with more values at its end
def Ext(-X: Cd.Val, -Y: Cd.Val) -> Data:
  Sigma<&2, &2, List<&2, Cd.Val>, W => {snocs(W, X) == Y : Cd.Val}>

def atom.old(+kd: List<&2, Cd.Def>, +X: Cd.Val, a: Cd.Atom, +w: Cd.Val, -v: Cd.Val,
  h: {Cd.Atom.val(kd, X, a) == Some{v} : Maybe<&2, Cd.Val>}) ->
  {Cd.Atom.val(kd, Cd.Val.snoc(X, w), a) == Some{v} : Maybe<&2, Cd.Val>}:
  match a:
    case Cd.Atom.loc{i}:
      at.old(X, i, w, v, h)
    case Cd.Atom.lab{_}:
      h
    case Cd.Atom.rfl{}:
      h
    case Cd.Atom.opq{}:
      h
    case Cd.Atom.nil{}:
      h
    case Cd.Atom.glo{_}:
      h
    case Cd.Atom.bad{}:
      h

def atom.snocs(W: List<&2, Cd.Val>, +kd: List<&2, Cd.Def>, +X: Cd.Val, +a: Cd.Atom, -v: Cd.Val,
  h: {Cd.Atom.val(kd, X, a) == Some{v} : Maybe<&2, Cd.Val>}) ->
  {Cd.Atom.val(kd, snocs(W, X), a) == Some{v} : Maybe<&2, Cd.Val>}:
  match W:
    case Nil{}:
      h
    case Con{+w, rest}:
      atom.snocs(rest, kd, Cd.Val.snoc(X, w), a, v, atom.old(kd, X, a, w, v, h))

def atom.ext(+kd: List<&2, Cd.Def>, +X: Cd.Val, -Y: Cd.Val, +a: Cd.Atom, -v: Cd.Val, x: Ext(X, Y),
  h: {Cd.Atom.val(kd, X, a) == Some{v} : Maybe<&2, Cd.Val>}) ->
  {Cd.Atom.val(kd, Y, a) == Some{v} : Maybe<&2, Cd.Val>}:
  (W, e) = x
  %e : {Cd.Atom.val(kd, _, a) == Some{v} : Maybe<&2, Cd.Val>}
  atom.snocs(W, kd, X, a, v, h)

def ext.refl(-X: Cd.Val) -> Ext(X, X):
  ([], {==})

# X with one value more goes on to Y
def ext.con(-X: Cd.Val, +w: Cd.Val, -Y: Cd.Val, x: Ext(Cd.Val.snoc(X, w), Y)) -> Ext(X, Y):
  (W, e) = x
  (Con{w, W}, e)

def ext.con2(-X: Cd.Val, +v: Cd.Val, +w: Cd.Val, -Y: Cd.Val, x: Ext(Cd.Val.snoc(Cd.Val.snoc(X, v), w), Y)) -> Ext(X, Y):
  ext.con(X, v, Y, ext.con(Cd.Val.snoc(X, v), w, Y, x))

def snocs_app(W: List<&2, Cd.Val>, +Z: List<&2, Cd.Val>, +X: Cd.Val) ->
  {snocs(List.append(&2, Cd.Val, W, Z), X) == snocs(Z, snocs(W, X)) : Cd.Val}:
  match W:
    case Nil{}:
      {==}
    case Con{+w, rest}:
      snocs_app(rest, Z, Cd.Val.snoc(X, w))

def ext.trans(+X: Cd.Val, -Y: Cd.Val, -Z: Cd.Val, x: Ext(X, Y), y: Ext(Y, Z)) -> Ext(X, Z):
  (+W, e) = x
  (+U, g) = y
  (List.append(&2, Cd.Val, W, U), Equal.trans(Cd.Val, snocs(List.append(&2, Cd.Val, W, U), X), snocs(U, snocs(W, X)), Z,
    snocs_app(W, U, X), (%Equal.sym(Cd.Val, snocs(W, X), Y, e) : {snocs(U, _) == Z : Cd.Val}; g : {snocs(U, snocs(W, X)) == Z : Cd.Val})))
