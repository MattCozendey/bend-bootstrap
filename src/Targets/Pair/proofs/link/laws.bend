# What one call can be
# ====================
#
# A call is from one role, one role runs it, and so on. m: the call with some number.

import Base
import ../../../../Shared/proofs/taut.bend as Tt
import ../../../../Shared/proofs/numop.bend as Q
import ../../link.bend as L
import ./inv.bend as I

def num.refl(a: Bool) -> {Tt.so(a, a) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def num.if(b: Bool, +a: U32, +k: U32, -r: U32, e: {U32.is_eq(a, k) == b : Bool}) -> {Tt.so(b && U32.is_eq(a, r), U32.is_eq(k, r)) == True{} : Bool}:
  match b:
    case True{}:
      %Q.eq.of(a, k, e) : {Tt.so(U32.is_eq(a, r), U32.is_eq(_, r)) == True{} : Bool}
      num.refl(U32.is_eq(a, r))
    case False{}:
      {==}

def num.one(+a: U32, +k: U32, -r: U32) -> {Tt.so(U32.is_eq(a, k) && U32.is_eq(a, r), U32.is_eq(k, r)) == True{} : Bool}:
  num.if(U32.is_eq(a, k), a, k, r, {==})

def has.so(a: Bool) -> {Tt.so(a, True{}) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def tk(m: Maybe<&2, U32>, +k: U32, -r: U32) -> {Tt.so(I.is_at(m, k) && I.is_at(m, r), U32.is_eq(k, r)) == True{} : Bool}:
  match m:
    case Some{+a}:
      num.one(a, k, r)
    case None{}:
      {==}

def has.O(m: Maybe<&2, L.Call>) -> {Tt.so(I.there(L.Call, m, x => L.Call.is_open(x)), Maybe.is_some(&2, L.Call, m)) == True{} : Bool}:
  match m:
    case Some{x}:
      has.so(L.Call.is_open(x))
    case None{}:
      {==}

def has.F(m: Maybe<&2, L.Call>, +v: L.Who) -> {Tt.so(I.there(L.Call, m, x => L.Who.is_same(L.Call.from(x), v)), Maybe.is_some(&2, L.Call, m)) == True{} : Bool}:
  match m:
    case Some{x}:
      has.so(L.Who.is_same(L.Call.from(x), v))
    case None{}:
      {==}

def has.T(m: Maybe<&2, L.Call>, +k: U32) -> {Tt.so(I.there(L.Call, m, x => U32.is_eq(L.Call.t(x), k)), Maybe.is_some(&2, L.Call, m)) == True{} : Bool}:
  match m:
    case Some{x}:
      has.so(U32.is_eq(L.Call.t(x), k))
    case None{}:
      {==}

def has.U(m: Maybe<&2, L.Call>, +k: U32) -> {Tt.so(I.there(L.Call, m, x => I.is_at(L.Call.under(x), k)), Maybe.is_some(&2, L.Call, m)) == True{} : Bool}:
  match m:
    case Some{x}:
      has.so(I.is_at(L.Call.under(x), k))
    case None{}:
      {==}

def has.Ui(m: Maybe<&2, L.Call>) -> {Tt.so(I.there(L.Call, m, x => Maybe.is_some(&2, U32, L.Call.under(x))), Maybe.is_some(&2, L.Call, m)) == True{} : Bool}:
  match m:
    case Some{x}:
      has.so(Maybe.is_some(&2, U32, L.Call.under(x)))
    case None{}:
      {==}

def has.R(m: Maybe<&2, L.Call>, +k: U32) -> {Tt.so(I.there(L.Call, m, x => I.is_at(L.Call.root(x), k)), Maybe.is_some(&2, L.Call, m)) == True{} : Bool}:
  match m:
    case Some{x}:
      has.so(I.is_at(L.Call.root(x), k))
    case None{}:
      {==}

def has.Ri(m: Maybe<&2, L.Call>) -> {Tt.so(I.there(L.Call, m, x => Maybe.is_some(&2, U32, L.Call.root(x))), Maybe.is_some(&2, L.Call, m)) == True{} : Bool}:
  match m:
    case Some{x}:
      has.so(Maybe.is_some(&2, U32, L.Call.root(x)))
    case None{}:
      {==}

def has.N(m: Maybe<&2, L.Call>, +v: L.Who) -> {Tt.so(I.there(L.Call, m, x => L.Runs.is_new(L.Call.runs(x), v)), Maybe.is_some(&2, L.Call, m)) == True{} : Bool}:
  match m:
    case Some{x}:
      has.so(L.Runs.is_new(L.Call.runs(x), v))
    case None{}:
      {==}

def has.A(m: Maybe<&2, L.Call>, +v: L.Who) -> {Tt.so(I.there(L.Call, m, x => L.Runs.is_at(L.Call.runs(x), v)), Maybe.is_some(&2, L.Call, m)) == True{} : Bool}:
  match m:
    case Some{x}:
      has.so(L.Runs.is_at(L.Call.runs(x), v))
    case None{}:
      {==}

def has.S(m: Maybe<&2, L.Call>, +v: L.Who) -> {Tt.so(I.there(L.Call, m, x => L.Runs.is_stop(L.Call.runs(x), v)), Maybe.is_some(&2, L.Call, m)) == True{} : Bool}:
  match m:
    case Some{x}:
      has.so(L.Runs.is_stop(L.Call.runs(x), v))
    case None{}:
      {==}

def has.Z(m: Maybe<&2, L.Call>) -> {Tt.so(I.there(L.Call, m, x => L.Runs.is_none(L.Call.runs(x))), Maybe.is_some(&2, L.Call, m)) == True{} : Bool}:
  match m:
    case Some{x}:
      has.so(L.Runs.is_none(L.Call.runs(x)))
    case None{}:
      {==}

def has.G(m: Maybe<&2, L.Call>) -> {Tt.so(I.there(L.Call, m, x => I.Runs.goes(L.Call.runs(x))), Maybe.is_some(&2, L.Call, m)) == True{} : Bool}:
  match m:
    case Some{x}:
      has.so(I.Runs.goes(L.Call.runs(x)))
    case None{}:
      {==}

def has.Sp(m: Maybe<&2, L.Call>) -> {Tt.so(I.there(L.Call, m, x => I.Runs.stops(L.Call.runs(x))), Maybe.is_some(&2, L.Call, m)) == True{} : Bool}:
  match m:
    case Some{x}:
      has.so(I.Runs.stops(L.Call.runs(x)))
    case None{}:
      {==}

def has.Nr0(m: Maybe<&2, L.Call>) -> {Tt.so(I.there(L.Call, m, x => L.Runs.is_near(L.Call.runs(x))), Maybe.is_some(&2, L.Call, m)) == True{} : Bool}:
  match m:
    case Some{x}:
      has.so(L.Runs.is_near(L.Call.runs(x)))
    case None{}:
      {==}

def has.An(m: Maybe<&2, L.Call>) -> {Tt.so(I.there(L.Call, m, x => L.Answer.is_none(L.Call.answer(x))), Maybe.is_some(&2, L.Call, m)) == True{} : Bool}:
  match m:
    case Some{x}:
      has.so(L.Answer.is_none(L.Call.answer(x)))
    case None{}:
      {==}

def has.Av(m: Maybe<&2, L.Call>, +k: U32) -> {Tt.so(I.there(L.Call, m, x => I.Answer.at(L.Call.answer(x), k)), Maybe.is_some(&2, L.Call, m)) == True{} : Bool}:
  match m:
    case Some{x}:
      has.so(I.Answer.at(L.Call.answer(x), k))
    case None{}:
      {==}

def has.K(m: Maybe<&2, L.Call>, +k: U32) -> {Tt.so(I.there(L.Call, m, x => U32.is_eq(L.Call.node(x), k)), Maybe.is_some(&2, L.Call, m)) == True{} : Bool}:
  match m:
    case Some{x}:
      has.so(U32.is_eq(L.Call.node(x), k))
    case None{}:
      {==}

def has.Pt(m: Maybe<&2, L.Call>, +k: U32) -> {Tt.so(I.there(L.Call, m, x => L.Dict.has(~Unit, L.Call.parts(x), k)), Maybe.is_some(&2, L.Call, m)) == True{} : Bool}:
  match m:
    case Some{x}:
      has.so(L.Dict.has(~Unit, L.Call.parts(x), k))
    case None{}:
      {==}

def has.Aw(m: Maybe<&2, L.Call>, +k: U32) -> {Tt.so(I.there(L.Call, m, x => L.Dict.has(~Unit, L.Call.away(x), k)), Maybe.is_some(&2, L.Call, m)) == True{} : Bool}:
  match m:
    case Some{x}:
      has.so(L.Dict.has(~Unit, L.Call.away(x), k))
    case None{}:
      {==}

def one.F(m: Maybe<&2, L.Call>, +v: L.Who, +w: L.Who) -> {Tt.so((I.there(L.Call, m, x => L.Who.is_same(L.Call.from(x), v)) && I.there(L.Call, m, x => L.Who.is_same(L.Call.from(x), w))), L.Who.is_same(v, w)) == True{} : Bool}:
  match m v w:
    case Some{L.Call{_, L.Who.one{}, _, _, _, _, _, _, _, _}} L.Who.one{} L.Who.one{}:
      {==}
    case Some{L.Call{_, L.Who.one{}, _, _, _, _, _, _, _, _}} L.Who.one{} L.Who.two{}:
      {==}
    case Some{L.Call{_, L.Who.one{}, _, _, _, _, _, _, _, _}} L.Who.one{} L.Who.out{}:
      {==}
    case Some{L.Call{_, L.Who.one{}, _, _, _, _, _, _, _, _}} L.Who.two{} L.Who.one{}:
      {==}
    case Some{L.Call{_, L.Who.one{}, _, _, _, _, _, _, _, _}} L.Who.two{} L.Who.two{}:
      {==}
    case Some{L.Call{_, L.Who.one{}, _, _, _, _, _, _, _, _}} L.Who.two{} L.Who.out{}:
      {==}
    case Some{L.Call{_, L.Who.one{}, _, _, _, _, _, _, _, _}} L.Who.out{} L.Who.one{}:
      {==}
    case Some{L.Call{_, L.Who.one{}, _, _, _, _, _, _, _, _}} L.Who.out{} L.Who.two{}:
      {==}
    case Some{L.Call{_, L.Who.one{}, _, _, _, _, _, _, _, _}} L.Who.out{} L.Who.out{}:
      {==}
    case Some{L.Call{_, L.Who.two{}, _, _, _, _, _, _, _, _}} L.Who.one{} L.Who.one{}:
      {==}
    case Some{L.Call{_, L.Who.two{}, _, _, _, _, _, _, _, _}} L.Who.one{} L.Who.two{}:
      {==}
    case Some{L.Call{_, L.Who.two{}, _, _, _, _, _, _, _, _}} L.Who.one{} L.Who.out{}:
      {==}
    case Some{L.Call{_, L.Who.two{}, _, _, _, _, _, _, _, _}} L.Who.two{} L.Who.one{}:
      {==}
    case Some{L.Call{_, L.Who.two{}, _, _, _, _, _, _, _, _}} L.Who.two{} L.Who.two{}:
      {==}
    case Some{L.Call{_, L.Who.two{}, _, _, _, _, _, _, _, _}} L.Who.two{} L.Who.out{}:
      {==}
    case Some{L.Call{_, L.Who.two{}, _, _, _, _, _, _, _, _}} L.Who.out{} L.Who.one{}:
      {==}
    case Some{L.Call{_, L.Who.two{}, _, _, _, _, _, _, _, _}} L.Who.out{} L.Who.two{}:
      {==}
    case Some{L.Call{_, L.Who.two{}, _, _, _, _, _, _, _, _}} L.Who.out{} L.Who.out{}:
      {==}
    case Some{L.Call{_, L.Who.out{}, _, _, _, _, _, _, _, _}} L.Who.one{} L.Who.one{}:
      {==}
    case Some{L.Call{_, L.Who.out{}, _, _, _, _, _, _, _, _}} L.Who.one{} L.Who.two{}:
      {==}
    case Some{L.Call{_, L.Who.out{}, _, _, _, _, _, _, _, _}} L.Who.one{} L.Who.out{}:
      {==}
    case Some{L.Call{_, L.Who.out{}, _, _, _, _, _, _, _, _}} L.Who.two{} L.Who.one{}:
      {==}
    case Some{L.Call{_, L.Who.out{}, _, _, _, _, _, _, _, _}} L.Who.two{} L.Who.two{}:
      {==}
    case Some{L.Call{_, L.Who.out{}, _, _, _, _, _, _, _, _}} L.Who.two{} L.Who.out{}:
      {==}
    case Some{L.Call{_, L.Who.out{}, _, _, _, _, _, _, _, _}} L.Who.out{} L.Who.one{}:
      {==}
    case Some{L.Call{_, L.Who.out{}, _, _, _, _, _, _, _, _}} L.Who.out{} L.Who.two{}:
      {==}
    case Some{L.Call{_, L.Who.out{}, _, _, _, _, _, _, _, _}} L.Who.out{} L.Who.out{}:
      {==}
    case None{} L.Who.one{} L.Who.one{}:
      {==}
    case None{} L.Who.one{} L.Who.two{}:
      {==}
    case None{} L.Who.one{} L.Who.out{}:
      {==}
    case None{} L.Who.two{} L.Who.one{}:
      {==}
    case None{} L.Who.two{} L.Who.two{}:
      {==}
    case None{} L.Who.two{} L.Who.out{}:
      {==}
    case None{} L.Who.out{} L.Who.one{}:
      {==}
    case None{} L.Who.out{} L.Who.two{}:
      {==}
    case None{} L.Who.out{} L.Who.out{}:
      {==}

def one.T(m: Maybe<&2, L.Call>, +k: U32, +r: U32) -> {Tt.so((I.there(L.Call, m, x => U32.is_eq(L.Call.t(x), k)) && I.there(L.Call, m, x => U32.is_eq(L.Call.t(x), r))), U32.is_eq(k, r)) == True{} : Bool}:
  match m:
    case Some{L.Call{_, _, +a, _, _, _, _, _, _, _}}:
      num.one(a, k, r)
    case None{}:
      {==}

def one.U(m: Maybe<&2, L.Call>, +k: U32, +r: U32) -> {Tt.so((I.there(L.Call, m, x => I.is_at(L.Call.under(x), k)) && I.there(L.Call, m, x => I.is_at(L.Call.under(x), r))), U32.is_eq(k, r)) == True{} : Bool}:
  match m:
    case Some{L.Call{_, _, _, a, _, _, _, _, _, _}}:
      tk(a, k, r)
    case None{}:
      {==}

def one.R(m: Maybe<&2, L.Call>, +k: U32, +r: U32) -> {Tt.so((I.there(L.Call, m, x => I.is_at(L.Call.root(x), k)) && I.there(L.Call, m, x => I.is_at(L.Call.root(x), r))), U32.is_eq(k, r)) == True{} : Bool}:
  match m:
    case Some{L.Call{_, _, _, _, a, _, _, _, _, _}}:
      tk(a, k, r)
    case None{}:
      {==}

def one.K(m: Maybe<&2, L.Call>, +k: U32, +r: U32) -> {Tt.so((I.there(L.Call, m, x => U32.is_eq(L.Call.node(x), k)) && I.there(L.Call, m, x => U32.is_eq(L.Call.node(x), r))), U32.is_eq(k, r)) == True{} : Bool}:
  match m:
    case Some{L.Call{+a, _, _, _, _, _, _, _, _, _}}:
      num.one(a, k, r)
    case None{}:
      {==}

def one.Av(m: Maybe<&2, L.Call>, +k: U32, +r: U32) -> {Tt.so((I.there(L.Call, m, x => I.Answer.at(L.Call.answer(x), k)) && I.there(L.Call, m, x => I.Answer.at(L.Call.answer(x), r))), U32.is_eq(k, r)) == True{} : Bool}:
  match m:
    case Some{L.Call{_, _, _, _, _, _, _, L.Answer.value{+a}, _, _}}:
      num.one(a, k, r)
    case Some{L.Call{_, _, _, _, _, _, _, L.Answer.none{}, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, _, L.Answer.local{}, _, _}}:
      {==}
    case None{}:
      {==}

def ex.N.A(m: Maybe<&2, L.Call>, +v: L.Who, +w: L.Who) -> {Tt.so(I.there(L.Call, m, x => L.Runs.is_new(L.Call.runs(x), v)), Bool.not(I.there(L.Call, m, x => L.Runs.is_at(L.Call.runs(x), w)))) == True{} : Bool}:
  match m v w:
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.one{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.one{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.one{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.two{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.two{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.two{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.out{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.out{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.out{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.one{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.one{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.one{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.two{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.two{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.two{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.out{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.out{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.out{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.one{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.one{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.one{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.two{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.two{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.two{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.out{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.out{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.out{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.one{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.one{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.one{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.two{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.two{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.two{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.out{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.out{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.out{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.one{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.one{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.one{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.two{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.two{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.two{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.out{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.out{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.out{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.one{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.one{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.one{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.two{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.two{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.two{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.out{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.out{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.out{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.one{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.one{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.one{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.two{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.two{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.two{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.out{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.out{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.out{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.one{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.one{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.one{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.two{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.two{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.two{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.out{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.out{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.out{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.one{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.one{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.one{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.two{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.two{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.two{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.out{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.out{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.out{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.one{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.one{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.one{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.two{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.two{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.two{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.out{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.out{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.out{} L.Who.out{}:
      {==}
    case None{} L.Who.one{} L.Who.one{}:
      {==}
    case None{} L.Who.one{} L.Who.two{}:
      {==}
    case None{} L.Who.one{} L.Who.out{}:
      {==}
    case None{} L.Who.two{} L.Who.one{}:
      {==}
    case None{} L.Who.two{} L.Who.two{}:
      {==}
    case None{} L.Who.two{} L.Who.out{}:
      {==}
    case None{} L.Who.out{} L.Who.one{}:
      {==}
    case None{} L.Who.out{} L.Who.two{}:
      {==}
    case None{} L.Who.out{} L.Who.out{}:
      {==}

def ex.N.S(m: Maybe<&2, L.Call>, +v: L.Who, +w: L.Who) -> {Tt.so(I.there(L.Call, m, x => L.Runs.is_new(L.Call.runs(x), v)), Bool.not(I.there(L.Call, m, x => L.Runs.is_stop(L.Call.runs(x), w)))) == True{} : Bool}:
  match m v w:
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.one{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.one{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.one{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.two{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.two{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.two{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.out{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.out{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.out{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.one{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.one{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.one{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.two{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.two{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.two{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.out{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.out{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.out{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.one{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.one{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.one{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.two{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.two{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.two{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.out{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.out{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.out{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.one{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.one{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.one{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.two{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.two{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.two{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.out{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.out{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.out{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.one{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.one{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.one{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.two{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.two{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.two{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.out{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.out{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.out{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.one{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.one{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.one{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.two{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.two{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.two{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.out{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.out{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.out{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.one{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.one{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.one{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.two{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.two{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.two{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.out{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.out{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.out{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.one{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.one{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.one{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.two{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.two{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.two{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.out{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.out{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.out{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.one{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.one{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.one{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.two{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.two{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.two{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.out{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.out{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.out{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.one{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.one{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.one{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.two{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.two{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.two{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.out{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.out{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.out{} L.Who.out{}:
      {==}
    case None{} L.Who.one{} L.Who.one{}:
      {==}
    case None{} L.Who.one{} L.Who.two{}:
      {==}
    case None{} L.Who.one{} L.Who.out{}:
      {==}
    case None{} L.Who.two{} L.Who.one{}:
      {==}
    case None{} L.Who.two{} L.Who.two{}:
      {==}
    case None{} L.Who.two{} L.Who.out{}:
      {==}
    case None{} L.Who.out{} L.Who.one{}:
      {==}
    case None{} L.Who.out{} L.Who.two{}:
      {==}
    case None{} L.Who.out{} L.Who.out{}:
      {==}

def ex.A.S(m: Maybe<&2, L.Call>, +v: L.Who, +w: L.Who) -> {Tt.so(I.there(L.Call, m, x => L.Runs.is_at(L.Call.runs(x), v)), Bool.not(I.there(L.Call, m, x => L.Runs.is_stop(L.Call.runs(x), w)))) == True{} : Bool}:
  match m v w:
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.one{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.one{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.one{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.two{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.two{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.two{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.out{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.out{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.out{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.one{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.one{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.one{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.two{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.two{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.two{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.out{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.out{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.out{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.one{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.one{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.one{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.two{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.two{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.two{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.out{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.out{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.out{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.one{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.one{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.one{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.two{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.two{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.two{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.out{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.out{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.out{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.one{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.one{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.one{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.two{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.two{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.two{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.out{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.out{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.out{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.one{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.one{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.one{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.two{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.two{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.two{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.out{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.out{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.out{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.one{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.one{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.one{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.two{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.two{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.two{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.out{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.out{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.out{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.one{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.one{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.one{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.two{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.two{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.two{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.out{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.out{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.out{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.one{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.one{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.one{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.two{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.two{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.two{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.out{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.out{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.out{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.one{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.one{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.one{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.two{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.two{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.two{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.out{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.out{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.out{} L.Who.out{}:
      {==}
    case None{} L.Who.one{} L.Who.one{}:
      {==}
    case None{} L.Who.one{} L.Who.two{}:
      {==}
    case None{} L.Who.one{} L.Who.out{}:
      {==}
    case None{} L.Who.two{} L.Who.one{}:
      {==}
    case None{} L.Who.two{} L.Who.two{}:
      {==}
    case None{} L.Who.two{} L.Who.out{}:
      {==}
    case None{} L.Who.out{} L.Who.one{}:
      {==}
    case None{} L.Who.out{} L.Who.two{}:
      {==}
    case None{} L.Who.out{} L.Who.out{}:
      {==}

def one.N(m: Maybe<&2, L.Call>, +v: L.Who, +w: L.Who) -> {Tt.so((I.there(L.Call, m, x => L.Runs.is_new(L.Call.runs(x), v)) && I.there(L.Call, m, x => L.Runs.is_new(L.Call.runs(x), w))), L.Who.is_same(v, w)) == True{} : Bool}:
  match m v w:
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.one{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.one{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.one{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.two{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.two{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.two{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.out{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.out{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.out{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.one{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.one{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.one{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.two{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.two{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.two{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.out{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.out{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.out{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.one{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.one{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.one{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.two{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.two{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.two{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.out{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.out{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.out{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.one{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.one{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.one{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.two{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.two{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.two{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.out{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.out{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.out{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.one{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.one{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.one{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.two{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.two{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.two{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.out{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.out{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.out{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.one{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.one{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.one{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.two{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.two{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.two{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.out{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.out{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.out{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.one{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.one{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.one{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.two{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.two{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.two{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.out{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.out{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.out{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.one{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.one{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.one{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.two{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.two{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.two{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.out{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.out{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.out{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.one{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.one{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.one{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.two{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.two{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.two{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.out{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.out{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.out{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.one{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.one{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.one{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.two{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.two{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.two{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.out{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.out{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.out{} L.Who.out{}:
      {==}
    case None{} L.Who.one{} L.Who.one{}:
      {==}
    case None{} L.Who.one{} L.Who.two{}:
      {==}
    case None{} L.Who.one{} L.Who.out{}:
      {==}
    case None{} L.Who.two{} L.Who.one{}:
      {==}
    case None{} L.Who.two{} L.Who.two{}:
      {==}
    case None{} L.Who.two{} L.Who.out{}:
      {==}
    case None{} L.Who.out{} L.Who.one{}:
      {==}
    case None{} L.Who.out{} L.Who.two{}:
      {==}
    case None{} L.Who.out{} L.Who.out{}:
      {==}

def z.N(m: Maybe<&2, L.Call>, +v: L.Who) -> {Tt.so(I.there(L.Call, m, x => L.Runs.is_new(L.Call.runs(x), v)), Bool.not(I.there(L.Call, m, x => L.Runs.is_none(L.Call.runs(x))))) == True{} : Bool}:
  match m v:
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.out{}:
      {==}
    case None{} L.Who.one{}:
      {==}
    case None{} L.Who.two{}:
      {==}
    case None{} L.Who.out{}:
      {==}

def one.A(m: Maybe<&2, L.Call>, +v: L.Who, +w: L.Who) -> {Tt.so((I.there(L.Call, m, x => L.Runs.is_at(L.Call.runs(x), v)) && I.there(L.Call, m, x => L.Runs.is_at(L.Call.runs(x), w))), L.Who.is_same(v, w)) == True{} : Bool}:
  match m v w:
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.one{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.one{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.one{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.two{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.two{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.two{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.out{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.out{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.out{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.one{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.one{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.one{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.two{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.two{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.two{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.out{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.out{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.out{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.one{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.one{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.one{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.two{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.two{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.two{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.out{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.out{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.out{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.one{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.one{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.one{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.two{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.two{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.two{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.out{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.out{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.out{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.one{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.one{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.one{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.two{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.two{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.two{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.out{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.out{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.out{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.one{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.one{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.one{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.two{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.two{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.two{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.out{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.out{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.out{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.one{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.one{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.one{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.two{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.two{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.two{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.out{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.out{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.out{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.one{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.one{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.one{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.two{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.two{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.two{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.out{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.out{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.out{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.one{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.one{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.one{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.two{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.two{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.two{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.out{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.out{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.out{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.one{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.one{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.one{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.two{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.two{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.two{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.out{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.out{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.out{} L.Who.out{}:
      {==}
    case None{} L.Who.one{} L.Who.one{}:
      {==}
    case None{} L.Who.one{} L.Who.two{}:
      {==}
    case None{} L.Who.one{} L.Who.out{}:
      {==}
    case None{} L.Who.two{} L.Who.one{}:
      {==}
    case None{} L.Who.two{} L.Who.two{}:
      {==}
    case None{} L.Who.two{} L.Who.out{}:
      {==}
    case None{} L.Who.out{} L.Who.one{}:
      {==}
    case None{} L.Who.out{} L.Who.two{}:
      {==}
    case None{} L.Who.out{} L.Who.out{}:
      {==}

def z.A(m: Maybe<&2, L.Call>, +v: L.Who) -> {Tt.so(I.there(L.Call, m, x => L.Runs.is_at(L.Call.runs(x), v)), Bool.not(I.there(L.Call, m, x => L.Runs.is_none(L.Call.runs(x))))) == True{} : Bool}:
  match m v:
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.out{}:
      {==}
    case None{} L.Who.one{}:
      {==}
    case None{} L.Who.two{}:
      {==}
    case None{} L.Who.out{}:
      {==}

def one.S(m: Maybe<&2, L.Call>, +v: L.Who, +w: L.Who) -> {Tt.so((I.there(L.Call, m, x => L.Runs.is_stop(L.Call.runs(x), v)) && I.there(L.Call, m, x => L.Runs.is_stop(L.Call.runs(x), w))), L.Who.is_same(v, w)) == True{} : Bool}:
  match m v w:
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.one{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.one{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.one{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.two{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.two{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.two{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.out{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.out{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.out{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.one{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.one{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.one{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.two{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.two{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.two{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.out{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.out{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.out{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.one{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.one{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.one{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.two{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.two{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.two{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.out{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.out{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.out{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.one{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.one{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.one{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.two{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.two{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.two{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.out{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.out{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.out{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.one{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.one{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.one{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.two{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.two{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.two{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.out{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.out{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.out{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.one{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.one{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.one{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.two{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.two{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.two{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.out{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.out{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.out{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.one{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.one{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.one{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.two{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.two{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.two{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.out{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.out{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.out{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.one{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.one{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.one{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.two{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.two{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.two{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.out{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.out{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.out{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.one{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.one{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.one{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.two{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.two{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.two{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.out{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.out{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.out{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.one{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.one{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.one{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.two{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.two{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.two{} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.out{} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.out{} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.out{} L.Who.out{}:
      {==}
    case None{} L.Who.one{} L.Who.one{}:
      {==}
    case None{} L.Who.one{} L.Who.two{}:
      {==}
    case None{} L.Who.one{} L.Who.out{}:
      {==}
    case None{} L.Who.two{} L.Who.one{}:
      {==}
    case None{} L.Who.two{} L.Who.two{}:
      {==}
    case None{} L.Who.two{} L.Who.out{}:
      {==}
    case None{} L.Who.out{} L.Who.one{}:
      {==}
    case None{} L.Who.out{} L.Who.two{}:
      {==}
    case None{} L.Who.out{} L.Who.out{}:
      {==}

def z.S(m: Maybe<&2, L.Call>, +v: L.Who) -> {Tt.so(I.there(L.Call, m, x => L.Runs.is_stop(L.Call.runs(x), v)), Bool.not(I.there(L.Call, m, x => L.Runs.is_none(L.Call.runs(x))))) == True{} : Bool}:
  match m v:
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.out{}:
      {==}
    case None{} L.Who.one{}:
      {==}
    case None{} L.Who.two{}:
      {==}
    case None{} L.Who.out{}:
      {==}

def g.N(m: Maybe<&2, L.Call>, +v: L.Who) -> {Tt.so(I.there(L.Call, m, x => L.Runs.is_new(L.Call.runs(x), v)), I.there(L.Call, m, x => I.Runs.goes(L.Call.runs(x)))) == True{} : Bool}:
  match m v:
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.out{}:
      {==}
    case None{} L.Who.one{}:
      {==}
    case None{} L.Who.two{}:
      {==}
    case None{} L.Who.out{}:
      {==}

def g.A(m: Maybe<&2, L.Call>, +v: L.Who) -> {Tt.so(I.there(L.Call, m, x => L.Runs.is_at(L.Call.runs(x), v)), I.there(L.Call, m, x => I.Runs.goes(L.Call.runs(x)))) == True{} : Bool}:
  match m v:
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.out{}:
      {==}
    case None{} L.Who.one{}:
      {==}
    case None{} L.Who.two{}:
      {==}
    case None{} L.Who.out{}:
      {==}

def g.S(m: Maybe<&2, L.Call>, +v: L.Who) -> {Tt.so(I.there(L.Call, m, x => L.Runs.is_stop(L.Call.runs(x), v)), (Bool.not(I.there(L.Call, m, x => I.Runs.goes(L.Call.runs(x)))) && I.there(L.Call, m, x => I.Runs.stops(L.Call.runs(x))))) == True{} : Bool}:
  match m v:
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}} L.Who.out{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.one{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.two{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}} L.Who.out{}:
      {==}
    case None{} L.Who.one{}:
      {==}
    case None{} L.Who.two{}:
      {==}
    case None{} L.Who.out{}:
      {==}

def g.sp(m: Maybe<&2, L.Call>) -> {Tt.so(I.there(L.Call, m, x => I.Runs.stops(L.Call.runs(x))), Bool.not(I.there(L.Call, m, x => I.Runs.goes(L.Call.runs(x))))) == True{} : Bool}:
  match m:
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}}:
      {==}
    case None{}:
      {==}

def g.z(m: Maybe<&2, L.Call>) -> {Tt.so(Maybe.is_some(&2, L.Call, m), (I.there(L.Call, m, x => L.Runs.is_none(L.Call.runs(x))) || (I.there(L.Call, m, x => I.Runs.goes(L.Call.runs(x))) || I.there(L.Call, m, x => I.Runs.stops(L.Call.runs(x)))))) == True{} : Bool}:
  match m:
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}}:
      {==}
    case None{}:
      {==}

def near(m: Maybe<&2, L.Call>) -> {Tt.so(I.there(L.Call, m, x => L.Runs.is_near(L.Call.runs(x))), I.there(L.Call, m, x => I.Runs.goes(L.Call.runs(x)))) == True{} : Bool}:
  match m:
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}}:
      {==}
    case None{}:
      {==}

def z.G(m: Maybe<&2, L.Call>) -> {Tt.so(I.there(L.Call, m, x => I.Runs.goes(L.Call.runs(x))), Bool.not(I.there(L.Call, m, x => L.Runs.is_none(L.Call.runs(x))))) == True{} : Bool}:
  match m:
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}}:
      {==}
    case None{}:
      {==}

def z.Sp(m: Maybe<&2, L.Call>) -> {Tt.so(I.there(L.Call, m, x => I.Runs.stops(L.Call.runs(x))), Bool.not(I.there(L.Call, m, x => L.Runs.is_none(L.Call.runs(x))))) == True{} : Bool}:
  match m:
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}}:
      {==}
    case None{}:
      {==}

def sp.all(m: Maybe<&2, L.Call>) -> {Tt.so(I.there(L.Call, m, x => I.Runs.stops(L.Call.runs(x))), (I.there(L.Call, m, x => L.Runs.is_stop(L.Call.runs(x), L.Who.one{})) || (I.there(L.Call, m, x => L.Runs.is_stop(L.Call.runs(x), L.Who.two{})) || I.there(L.Call, m, x => L.Runs.is_stop(L.Call.runs(x), L.Who.out{}))))) == True{} : Bool}:
  match m:
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}}:
      {==}
    case None{}:
      {==}

def g.all(m: Maybe<&2, L.Call>) -> {Tt.so(I.there(L.Call, m, x => I.Runs.goes(L.Call.runs(x))), (I.there(L.Call, m, x => L.Runs.is_new(L.Call.runs(x), L.Who.one{})) || (I.there(L.Call, m, x => L.Runs.is_new(L.Call.runs(x), L.Who.two{})) || (I.there(L.Call, m, x => L.Runs.is_new(L.Call.runs(x), L.Who.out{})) || (I.there(L.Call, m, x => L.Runs.is_at(L.Call.runs(x), L.Who.one{})) || (I.there(L.Call, m, x => L.Runs.is_at(L.Call.runs(x), L.Who.two{})) || I.there(L.Call, m, x => L.Runs.is_at(L.Call.runs(x), L.Who.out{})))))))) == True{} : Bool}:
  match m:
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.one{}}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.two{}}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{L.Who.out{}}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.one{}}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.two{}}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.at{L.Who.out{}}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.one{}}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.two{}}, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, L.Runs.stop{L.Who.out{}}, _, _, _}}:
      {==}
    case None{}:
      {==}

def f.all(m: Maybe<&2, L.Call>) -> {Tt.so(Maybe.is_some(&2, L.Call, m), (I.there(L.Call, m, x => L.Who.is_same(L.Call.from(x), L.Who.one{})) || (I.there(L.Call, m, x => L.Who.is_same(L.Call.from(x), L.Who.two{})) || I.there(L.Call, m, x => L.Who.is_same(L.Call.from(x), L.Who.out{}))))) == True{} : Bool}:
  match m:
    case Some{L.Call{_, L.Who.one{}, _, _, _, _, _, _, _, _}}:
      {==}
    case Some{L.Call{_, L.Who.two{}, _, _, _, _, _, _, _, _}}:
      {==}
    case Some{L.Call{_, L.Who.out{}, _, _, _, _, _, _, _, _}}:
      {==}
    case None{}:
      {==}

def u.is(m: Maybe<&2, L.Call>, +k: U32) -> {Tt.so(I.there(L.Call, m, x => I.is_at(L.Call.under(x), k)), I.there(L.Call, m, x => Maybe.is_some(&2, U32, L.Call.under(x)))) == True{} : Bool}:
  match m:
    case Some{L.Call{_, _, _, Some{a}, _, _, _, _, _, _}}:
      has.so(U32.is_eq(a, k))
    case Some{L.Call{_, _, _, None{}, _, _, _, _, _, _}}:
      {==}
    case None{}:
      {==}

def r.is(m: Maybe<&2, L.Call>, +k: U32) -> {Tt.so(I.there(L.Call, m, x => I.is_at(L.Call.root(x), k)), I.there(L.Call, m, x => Maybe.is_some(&2, U32, L.Call.root(x)))) == True{} : Bool}:
  match m:
    case Some{L.Call{_, _, _, _, Some{a}, _, _, _, _, _}}:
      has.so(U32.is_eq(a, k))
    case Some{L.Call{_, _, _, _, None{}, _, _, _, _, _}}:
      {==}
    case None{}:
      {==}

def an(m: Maybe<&2, L.Call>, +k: U32) -> {Tt.so(I.there(L.Call, m, x => I.Answer.at(L.Call.answer(x), k)), Bool.not(I.there(L.Call, m, x => L.Answer.is_none(L.Call.answer(x))))) == True{} : Bool}:
  match m:
    case Some{L.Call{_, _, _, _, _, _, _, L.Answer.value{a}, _, +a}}:
      has.so(U32.is_eq(a, k))
    case Some{L.Call{_, _, _, _, _, _, _, L.Answer.none{}, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, _, L.Answer.local{}, _, _}}:
      {==}
    case None{}:
      {==}
