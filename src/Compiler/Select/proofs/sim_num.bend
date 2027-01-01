# selection: numbers
# ==================
#
# A relation or an operation on numbers gives in the low language what it gives in Flow,
# as long as a word holds the result.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/numop.bend as Q
import ../../Native/impl.bend as Nt
import ../../Native/proofs/calc.bend as Nc
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_num.bend as M
import ../../Runtime/proofs/gc_fits.bend as Fit
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_val.bend as Sv
import ../../../Shared/f32.bend as F32

# Relations
# ---------

def word.bit(same: Bool, -a: Nat, -b: Nat) -> {Nt.Rel.word(same, Nt.Rel.bit{}, a, b) == None{} : Maybe<&2, Bool>}:
  match same:
    case True{}:
      {==}
    case False{}:
      {==}

# a relation that looks at one number gives the same for any second one
def rel.bit(x: Nt.Number, y: Nt.Number, z: Nt.Number, +b: Bool, e: {Nt.Rel.run(Nt.Rel.bit{}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Nt.Rel.run(Nt.Rel.bit{}, x, z) == Some{b} : Maybe<&2, Bool>}:
  match x y z:
    case Nt.Number.nat{0n} Nt.Number.nat{+j} +z0:
      K.none.some(Bool, {Nt.Rel.run(Nt.Rel.bit{}, Nt.Number.nat{0n}, z0) == Some{b} : Maybe<&2, Bool>}, b, e)
    case Nt.Number.nat{0n} Nt.Number.u32{+q1} +z0:
      K.none.some(Bool, {Nt.Rel.run(Nt.Rel.bit{}, Nt.Number.nat{0n}, z0) == Some{b} : Maybe<&2, Bool>}, b, e)
    case Nt.Number.nat{0n} Nt.Number.word{+j, +q1} +z0:
      K.none.some(Bool, {Nt.Rel.run(Nt.Rel.bit{}, Nt.Number.nat{0n}, z0) == Some{b} : Maybe<&2, Bool>}, b, e)
    case Nt.Number.nat{1n+(+i)} Nt.Number.nat{+j} +z0:
      K.none.some(Bool, {Nt.Rel.run(Nt.Rel.bit{}, Nt.Number.nat{1n+i}, z0) == Some{b} : Maybe<&2, Bool>}, b, e)
    case Nt.Number.nat{1n+(+i)} Nt.Number.u32{+q1} +z0:
      K.none.some(Bool, {Nt.Rel.run(Nt.Rel.bit{}, Nt.Number.nat{1n+i}, z0) == Some{b} : Maybe<&2, Bool>}, b, e)
    case Nt.Number.nat{1n+(+i)} Nt.Number.word{+j, +q1} +z0:
      K.none.some(Bool, {Nt.Rel.run(Nt.Rel.bit{}, Nt.Number.nat{1n+i}, z0) == Some{b} : Maybe<&2, Bool>}, b, e)
    case Nt.Number.u32{U32{+q}} Nt.Number.nat{+j} +z0:
      K.none.some(Bool, {Nt.Rel.run(Nt.Rel.bit{}, Nt.Number.u32{U32{q}}, z0) == Some{b} : Maybe<&2, Bool>}, b, e)
    case Nt.Number.u32{U32{+q}} Nt.Number.u32{+q1} +z0:
      K.none.some(Bool, {Nt.Rel.run(Nt.Rel.bit{}, Nt.Number.u32{U32{q}}, z0) == Some{b} : Maybe<&2, Bool>}, b, e)
    case Nt.Number.u32{U32{+q}} Nt.Number.word{+j, +q1} +z0:
      K.none.some(Bool, {Nt.Rel.run(Nt.Rel.bit{}, Nt.Number.u32{U32{q}}, z0) == Some{b} : Maybe<&2, Bool>}, b, e)
    case Nt.Number.word{0n, +q} Nt.Number.nat{+j} +z0:
      K.none.some(Bool, {Nt.Rel.run(Nt.Rel.bit{}, Nt.Number.word{0n, q}, z0) == Some{b} : Maybe<&2, Bool>}, b, e)
    case Nt.Number.word{0n, +q} Nt.Number.u32{+q1} +z0:
      K.none.some(Bool, {Nt.Rel.run(Nt.Rel.bit{}, Nt.Number.word{0n, q}, z0) == Some{b} : Maybe<&2, Bool>}, b, e)
    case Nt.Number.word{0n, +q} Nt.Number.word{+j, +q1} +z0:
      K.none.some(Bool, {Nt.Rel.run(Nt.Rel.bit{}, Nt.Number.word{0n, q}, z0) == Some{b} : Maybe<&2, Bool>}, b, (%word.bit(Nat.is_eq(0n, j), Word.to_nat(0n, q), Word.to_nat(j, q1)) : {_ == Some{b} : Maybe<&2, Bool>}; e))
    case Nt.Number.word{1n+(+i), WCon{+c, +q}} Nt.Number.nat{_} Nt.Number.nat{_}:
      e
    case Nt.Number.word{1n+(+i), WCon{+c, +q}} Nt.Number.nat{_} Nt.Number.u32{_}:
      e
    case Nt.Number.word{1n+(+i), WCon{+c, +q}} Nt.Number.nat{_} Nt.Number.word{_, _}:
      e
    case Nt.Number.word{1n+(+i), WCon{+c, +q}} Nt.Number.u32{_} Nt.Number.nat{_}:
      e
    case Nt.Number.word{1n+(+i), WCon{+c, +q}} Nt.Number.u32{_} Nt.Number.u32{_}:
      e
    case Nt.Number.word{1n+(+i), WCon{+c, +q}} Nt.Number.u32{_} Nt.Number.word{_, _}:
      e
    case Nt.Number.word{1n+(+i), WCon{+c, +q}} Nt.Number.word{_, _} Nt.Number.nat{_}:
      e
    case Nt.Number.word{1n+(+i), WCon{+c, +q}} Nt.Number.word{_, _} Nt.Number.u32{_}:
      e
    case Nt.Number.word{1n+(+i), WCon{+c, +q}} Nt.Number.word{_, _} Nt.Number.word{_, _}:
      e

def rel.maybe(r: Nt.Rel, +x: Nt.Number, +y: Nt.Number, +z: Maybe<&2, Nt.Number>, +b: Bool, second: Nc.Second(Nt.Rel.is_two(r), y, z), e: {Nt.Rel.run(r, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {Nt.Rel.maybe(r, Some{x}, z) == Some{b} : Maybe<&2, Bool>}:
  match r:
    case Nt.Rel.eq{}:
      %Equal.sym(Maybe<&2, Nt.Number>, z, Some{y}, second) : {Nt.Rel.maybe(Nt.Rel.eq{}, Some{x}, _) == Some{b} : Maybe<&2, Bool>}
      e
    case Nt.Rel.lt{}:
      %Equal.sym(Maybe<&2, Nt.Number>, z, Some{y}, second) : {Nt.Rel.maybe(Nt.Rel.lt{}, Some{x}, _) == Some{b} : Maybe<&2, Bool>}
      e
    case Nt.Rel.bit{}:
      rel.bit(x, y, x, b, e)

# whether the value v can be the second operand
def Second.ok(two: Bool, v: Fl.Val) -> Bool:
  match two:
    case True{}:
      Maybe.is_some(&2, Nt.Number, Fl.Val.number(v))
    case False{}:
      True{}

def second.some(m: Maybe<&2, Nt.Number>, -z: Maybe<&2, Nt.Number>, h: Ss.T(Maybe.is_some(&2, Nt.Number, m)), e: {z == m : Maybe<&2, Nt.Number>}) -> {z == Some{Fl.Number.or(m)} : Maybe<&2, Nt.Number>}:
  match m:
    case Some{+x}:
      e
    case None{}:
      K.ff({z == Some{Fl.Number.or(None{})} : Maybe<&2, Nt.Number>}, h)

# the word of a number has this number
def number.word(v: Fl.Val, +a: Sv.Ad, h: Ss.T(Maybe.is_some(&2, Nt.Number, Fl.Val.number(v)))) -> {Nt.Wd.number(Sv.Val.word(v, a)) == Fl.Val.number(v) : Maybe<&2, Nt.Number>}:
  match v:
    case Fl.Val.lab{+k1}:
      K.ff({Nt.Wd.number(Sv.Val.word(Fl.Val.lab{k1}, a)) == Fl.Val.number(Fl.Val.lab{k1}) : Maybe<&2, Nt.Number>}, h)
    case Fl.Val.rfl{}:
      K.ff({Nt.Wd.number(Sv.Val.word(Fl.Val.rfl{}, a)) == Fl.Val.number(Fl.Val.rfl{}) : Maybe<&2, Nt.Number>}, h)
    case Fl.Val.opq{}:
      K.ff({Nt.Wd.number(Sv.Val.word(Fl.Val.opq{}, a)) == Fl.Val.number(Fl.Val.opq{}) : Maybe<&2, Nt.Number>}, h)
    case Fl.Val.tup{+q1, +a1, +b1}:
      K.ff({Nt.Wd.number(Sv.Val.word(Fl.Val.tup{q1, a1, b1}, a)) == Fl.Val.number(Fl.Val.tup{q1, a1, b1}) : Maybe<&2, Nt.Number>}, h)
    case Fl.Val.ctor{+k1, +vs1}:
      K.ff({Nt.Wd.number(Sv.Val.word(Fl.Val.ctor{k1, vs1}, a)) == Fl.Val.number(Fl.Val.ctor{k1, vs1}) : Maybe<&2, Nt.Number>}, h)
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.u32{U32{_}}:
      {==}
    case Fl.Val.word{_, _}:
      {==}
    case Fl.Val.odd{+k1}:
      K.ff({Nt.Wd.number(Sv.Val.word(Fl.Val.odd{k1}, a)) == Fl.Val.number(Fl.Val.odd{k1}) : Maybe<&2, Nt.Number>}, h)
    case Fl.Val.fun{+f1, +vs1}:
      K.ff({Nt.Wd.number(Sv.Val.word(Fl.Val.fun{f1, vs1}, a)) == Fl.Val.number(Fl.Val.fun{f1, vs1}) : Maybe<&2, Nt.Number>}, h)
    case Fl.Val.exp{+f1, +vs1}:
      K.ff({Nt.Wd.number(Sv.Val.word(Fl.Val.exp{f1, vs1}, a)) == Fl.Val.number(Fl.Val.exp{f1, vs1}) : Maybe<&2, Nt.Number>}, h)
    case Fl.Val.nil{}:
      K.ff({Nt.Wd.number(Sv.Val.word(Fl.Val.nil{}, a)) == Fl.Val.number(Fl.Val.nil{}) : Maybe<&2, Nt.Number>}, h)
    case Fl.Val.con{+a1, +b1}:
      K.ff({Nt.Wd.number(Sv.Val.word(Fl.Val.con{a1, b1}, a)) == Fl.Val.number(Fl.Val.con{a1, b1}) : Maybe<&2, Nt.Number>}, h)

def number.is(+u: Fl.Val, +i: Sv.Ad, +y: Nt.Number, +e: {Fl.Val.number(u) == Some{y} : Maybe<&2, Nt.Number>}) -> {Nt.Wd.number(Sv.Val.word(u, i)) == Some{y} : Maybe<&2, Nt.Number>}:
  Equal.trans(Maybe<&2, Nt.Number>, Nt.Wd.number(Sv.Val.word(u, i)), Fl.Val.number(u), Some{y},
    number.word(u, i, (%Equal.sym(Maybe<&2, Nt.Number>, Fl.Val.number(u), Some{y}, e) : Ss.T(Maybe.is_some(&2, Nt.Number, _)); {==})), e)

def second.word(two: Bool, +v: Fl.Val, +a: Sv.Ad, h: Ss.T(Second.ok(two, v))) -> Nc.Second(two, Fl.Number.or(Fl.Val.number(v)), Nt.Wd.number(Sv.Val.word(v, a))):
  match two:
    case True{}:
      +g = h
      second.some(Fl.Val.number(v), Nt.Wd.number(Sv.Val.word(v, a)), g, number.word(v, a, g))
    case False{}:
      Unit{}

# the test of the words of two values says what the relation says of the values
def test.rel(v: Fl.Val, +r: Nt.Rel, +w: Fl.Val, +a: Sv.Ad, +c: Sv.Ad, +b: Bool, second: Ss.T(Second.ok(Nt.Rel.is_two(r), w)), e: {Fl.Rel.run(r, v, w) == Some{b} : Maybe<&2, Bool>}) ->
  {Nt.Test.run(Nt.Test.rel{r}, Sv.Val.word(v, a), Sv.Val.word(w, c)) == Some{b} : Maybe<&2, Bool>}:
  match v:
    case Fl.Val.lab{+k1}:
      K.none.some(Bool, {Nt.Test.run(Nt.Test.rel{r}, Sv.Val.word(Fl.Val.lab{k1}, a), Sv.Val.word(w, c)) == Some{b} : Maybe<&2, Bool>}, b, e)
    case Fl.Val.rfl{}:
      K.none.some(Bool, {Nt.Test.run(Nt.Test.rel{r}, Sv.Val.word(Fl.Val.rfl{}, a), Sv.Val.word(w, c)) == Some{b} : Maybe<&2, Bool>}, b, e)
    case Fl.Val.opq{}:
      K.none.some(Bool, {Nt.Test.run(Nt.Test.rel{r}, Sv.Val.word(Fl.Val.opq{}, a), Sv.Val.word(w, c)) == Some{b} : Maybe<&2, Bool>}, b, e)
    case Fl.Val.tup{+q1, +a1, +b1}:
      K.none.some(Bool, {Nt.Test.run(Nt.Test.rel{r}, Sv.Val.word(Fl.Val.tup{q1, a1, b1}, a), Sv.Val.word(w, c)) == Some{b} : Maybe<&2, Bool>}, b, e)
    case Fl.Val.ctor{+k1, +vs1}:
      K.none.some(Bool, {Nt.Test.run(Nt.Test.rel{r}, Sv.Val.word(Fl.Val.ctor{k1, vs1}, a), Sv.Val.word(w, c)) == Some{b} : Maybe<&2, Bool>}, b, e)
    case Fl.Val.nat{+n1}:
      rel.maybe(r, Nt.Number.nat{n1}, Fl.Number.or(Fl.Val.number(w)), Nt.Wd.number(Sv.Val.word(w, c)), b, second.word(Nt.Rel.is_two(r), w, c, second), e)
    case Fl.Val.u32{U32{+q}}:
      rel.maybe(r, Nt.Number.u32{U32{q}}, Fl.Number.or(Fl.Val.number(w)), Nt.Wd.number(Sv.Val.word(w, c)), b, second.word(Nt.Rel.is_two(r), w, c, second), e)
    case Fl.Val.word{+n1, +w1}:
      rel.maybe(r, Nt.Number.word{n1, w1}, Fl.Number.or(Fl.Val.number(w)), Nt.Wd.number(Sv.Val.word(w, c)), b, second.word(Nt.Rel.is_two(r), w, c, second), e)
    case Fl.Val.odd{+k1}:
      K.none.some(Bool, {Nt.Test.run(Nt.Test.rel{r}, Sv.Val.word(Fl.Val.odd{k1}, a), Sv.Val.word(w, c)) == Some{b} : Maybe<&2, Bool>}, b, e)
    case Fl.Val.fun{+f1, +vs1}:
      K.none.some(Bool, {Nt.Test.run(Nt.Test.rel{r}, Sv.Val.word(Fl.Val.fun{f1, vs1}, a), Sv.Val.word(w, c)) == Some{b} : Maybe<&2, Bool>}, b, e)
    case Fl.Val.exp{+f1, +vs1}:
      K.none.some(Bool, {Nt.Test.run(Nt.Test.rel{r}, Sv.Val.word(Fl.Val.exp{f1, vs1}, a), Sv.Val.word(w, c)) == Some{b} : Maybe<&2, Bool>}, b, e)
    case Fl.Val.nil{}:
      K.none.some(Bool, {Nt.Test.run(Nt.Test.rel{r}, Sv.Val.word(Fl.Val.nil{}, a), Sv.Val.word(w, c)) == Some{b} : Maybe<&2, Bool>}, b, e)
    case Fl.Val.con{+a1, +b1}:
      K.none.some(Bool, {Nt.Test.run(Nt.Test.rel{r}, Sv.Val.word(Fl.Val.con{a1, b1}, a), Sv.Val.word(w, c)) == Some{b} : Maybe<&2, Bool>}, b, e)

# Operations
# ----------
