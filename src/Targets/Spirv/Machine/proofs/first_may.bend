# The words that a turn of the first lane may touch while the other lanes have no work
# ====================================================================================
#
# Before the first call of a turn, and in the look for forks, the first lane writes its machine, its mode, and the four words of a scan in bulk. It reads its own slice. All of that is in the zones
# that the deal of a dispatch gives it, whatever the bank is and however many lanes there are.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/bools.bend as Bo
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ./control.bend as C
import ./control_own.bend as Co
import ./deals.bend as D
import ./slice.bend as Sc
import ./slice_touched.bend as Sl
import ./slice_zones.bend as Zn
import ./first_view.bend as Fv
import ./together.bend as T
import ./zones.bend as Zo

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# the links that it may write: the first 50, which are its questions, its mode and its clock, the words of a scan, and the word At.asks of ../group.bend, which says for what it waits
def Link.free(+d: Nat) -> Bool:
  Nat.is_lt(d, 50n) || ((Nat.is_le(96n, d) && Nat.is_lt(d, 100n)) || Nat.is_eq(d, 123n))

def Word.may(w: Bool, +two: Nat, +j: Nat) -> Bool:
  match w:
    case True{}:
      (Nat.is_lt(j, Co.Rel(two)) && Bool.not(C.Common(j))) || (Nat.is_le(Co.Rel(two), j) && Link.free(Nat.sub(j, Co.Rel(two))))
    case False{}:
      Nat.is_lt(j, Nat.add(Co.Rel(two), 128n))

def Touch.may(+two: Nat, t: T.Touch) -> Bool:
  match t:
    case T.Touch{w, b, i}:
      Bool.not(U32.is_eq(b, 0)) || Word.may(w, two, U32.to_nat(i))

def Touches.may(+two: Nat, ts: T.Touches()) -> Bool:
  match ts:
    case Nil{}:
      True{}
    case Con{t, rest}:
      Touch.may(two, t) && Touches.may(two, rest)

# Who has the word
# ----------------

def reg(j: Nat, +two: Nat, h: Yes(Nat.is_lt(j, Co.Rel(two))), g: Yes(Bool.not(C.Common(j)))) -> Co.Has(C.Regs(0n, two), j, 1n):
  match j:
    case 0n:
      {==}
    case 1n:
      K.ff(Co.Has(C.Regs(0n, two), 1n, 1n), g)
    case 2n:
      K.ff(Co.Has(C.Regs(0n, two), 2n, 1n), g)
    case 3n++r:
      %Equal.sym(Nat, Nat.sub(r, 0n), r, K.sub.zero(r)) : {Bool.pick(Maybe<&2, Nat>, Nat.is_lt(r, 0n), Some{0n}, C.Who([C.Part{Nat.add(125n, Nat.mul(32n, two)), 1n}], _)) == Some{1n} : Maybe<&2, Nat>}
      %Equal.sym(Bool, Nat.is_lt(r, 0n), False{}, K.lt.none(r)) : {Bool.pick(Maybe<&2, Nat>, _, Some{0n}, C.Who([C.Part{Nat.add(125n, Nat.mul(32n, two)), 1n}], r)) == Some{1n} : Maybe<&2, Nat>}
      %Equal.sym(Bool, Nat.is_lt(r, Nat.add(125n, Nat.mul(32n, two))), True{}, h) : {Bool.pick(Maybe<&2, Nat>, _, Some{1n}, None{}) == Some{1n} : Maybe<&2, Nat>}
      {==}

def free.at(d: Nat, +b: Bool, +w: U32, h: Yes(Nat.is_lt(d, 4n))) -> Co.Has(C.Links(0n, b, w), Nat.add(96n, d), 1n):
  match d:
    case 0n:
      Co.link(0n, b, w, 96n, {==})
    case 1n:
      Co.link(0n, b, w, 97n, {==})
    case 2n:
      Co.link(0n, b, w, 98n, {==})
    case 3n:
      Co.link(0n, b, w, 99n, {==})
    case 4n++q:
      K.lt.zero(Co.Has(C.Links(0n, b, w), Nat.add(100n, q), 1n), q, h)

def free.sum(+d: Nat, +b: Bool, +w: U32, +e: {Nat.add(96n, Nat.sub(d, 96n)) == d : Nat}, h: Yes(Nat.is_lt(d, 100n))) -> Co.Has(C.Links(0n, b, w), d, 1n):
  %e : Co.Has(C.Links(0n, b, w), _, 1n)
  free.at(Nat.sub(d, 96n), b, w, (%Equal.sym(Nat, Nat.add(96n, Nat.sub(d, 96n)), d, e) : Yes(Nat.is_lt(_, 100n)); h))

# the links behind the first 50
def Behind(+b: Bool, +w: U32) -> C.Parts():
  C.And(C.Banks(b, 1n, 1n), C.And(C.Banks(b, 1n, 1n), Con{C.Part{28n, 1n}, C.And(C.Banks(b, 1n, 1n), Con{C.Part{6n, 1n}, C.And(C.Away(6n, 0n, w), Con{C.Part{11n, 1n}, C.And(C.Banks(b, 1n, 1n), C.And(C.Banks(b, 5n, 1n), [C.Part{9n, 1n}]))})})}))

def free(+d: Nat, +b: Bool, +w: U32, h: Yes(Link.free(d))) -> Co.Has(C.Links(0n, b, w), d, 1n):
  Bo.or.case(Nat.is_lt(d, 50n), (Nat.is_le(96n, d) && Nat.is_lt(d, 100n)) || Nat.is_eq(d, 123n), Co.Has(C.Links(0n, b, w), d, 1n), h,
    e => (%Equal.sym(Bool, Nat.is_lt(d, 50n), True{}, e) : {Bool.pick(Maybe<&2, Nat>, _, Some{1n}, C.Who(Behind(b, w), Nat.sub(d, 50n))) == Some{1n} : Maybe<&2, Nat>}; {==}),
    q => Bo.or.case(Nat.is_le(96n, d) && Nat.is_lt(d, 100n), Nat.is_eq(d, 123n), Co.Has(C.Links(0n, b, w), d, 1n), q,
      +g => free.sum(d, b, w, K.le.sub(96n, d, K.and.l(Nat.is_le(96n, d), Nat.is_lt(d, 100n), g)), K.and.r(Nat.is_le(96n, d), Nat.is_lt(d, 100n), g)),
      e => (%Equal.sym(Nat, d, 123n, K.eq.nat(d, 123n, e)) : Co.Has(C.Links(0n, b, w), _, 1n); Co.link(0n, b, w, 123n, {==}))))

# no part has another lane
def Low(ps: C.Parts()) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{C.Part{_, +p}, rest}:
      K.P2(Either<&2, &2, {p == 0n : Nat}, {p == 1n : Nat}>, Low(rest))

def One(+ps: C.Parts(), +j: Nat) -> Data:
  Either<&2, &2, Co.Has(ps, j, 0n), Co.Has(ps, j, 1n)>

def low.of(x: Bool, +n: Nat, +p: Nat, +rest: C.Parts(), +j: Nat, +ex: {Nat.is_lt(j, n) == x : Bool}, o: Either<&2, &2, {p == 0n : Nat}, {p == 1n : Nat}>, go: @g: {Nat.is_lt(j, n) == False{} : Bool} -> One(rest, Nat.sub(j, n))) ->
  Either<&2, &2, {Bool.pick(Maybe<&2, Nat>, x, Some{p}, C.Who(rest, Nat.sub(j, n))) == Some{0n} : Maybe<&2, Nat>}, {Bool.pick(Maybe<&2, Nat>, x, Some{p}, C.Who(rest, Nat.sub(j, n))) == Some{1n} : Maybe<&2, Nat>}>:
  match x o:
    case True{} Inl{e}:
      Inl{Equal.cong(Nat, Maybe<&2, Nat>, z => Some{z}, p, 0n, e)}
    case True{} Inr{e}:
      Inr{Equal.cong(Nat, Maybe<&2, Nat>, z => Some{z}, p, 1n, e)}
    case False{} _:
      go(ex)

# what is behind n of n + m
def behind(j: Nat, n: Nat, +m: Nat, h: Yes(Nat.is_lt(j, Nat.add(n, m))), g: {Nat.is_lt(j, n) == False{} : Bool}) -> Yes(Nat.is_lt(Nat.sub(j, n), m)):
  match j n:
    case +j 0n:
      %Equal.sym(Nat, Nat.sub(j, 0n), j, K.sub.zero(j)) : Yes(Nat.is_lt(_, m))
      h
    case 0n 1n+(+k):
      K.ft(Yes(Nat.is_lt(0n, m)), g)
    case 1n+(+i) 1n+(+k):
      behind(i, k, m, h, g)

def low(ps: C.Parts(), +j: Nat, +h: Yes(Nat.is_lt(j, C.Len(ps))), a: Low(ps)) -> One(ps, j):
  match ps a:
    case Nil{} _:
      K.lt.zero(One(Nil{}, j), j, h)
    case Con{C.Part{+n, +p}, +rest} Tuple{o, +more}:
      low.of(Nat.is_lt(j, n), n, p, rest, j, {==}, o, g => low(rest, Nat.sub(j, n), behind(j, n, C.Len(rest), h, g), more))

def bit(x: Bool) -> Either<&2, &2, {Bool.pick(Nat, x, 0n, 1n) == 0n : Nat}, {Bool.pick(Nat, x, 0n, 1n) == 1n : Nat}>:
  match x:
    case True{}:
      Inl{{==}}
    case False{}:
      Inr{{==}}

def links.low(b: Bool, +w: U32) -> Low(C.Links(0n, b, w)):
  match b:
    case False{}:
      (Inr{{==}}, (Inl{{==}}, (Inr{{==}}, (Inl{{==}}, (Inr{{==}}, (Inr{{==}}, (Inl{{==}}, (Inr{{==}}, (Inr{{==}}, (bit(U32.is_lt(U32.shln(1, 0n), w)), (bit(U32.is_lt(U32.shln(1, 1n), w)), (bit(U32.is_lt(U32.shln(1, 2n), w)), (bit(U32.is_lt(U32.shln(1, 3n), w)), (bit(U32.is_lt(U32.shln(1, 4n), w)), (bit(U32.is_lt(U32.shln(1, 5n), w)), (Inr{{==}}, (Inl{{==}}, (Inr{{==}}, (Inl{{==}}, (Inr{{==}}, (Inr{{==}}, Unit{})))))))))))))))))))))
    case True{}:
      (Inr{{==}}, (Inr{{==}}, (Inl{{==}}, (Inr{{==}}, (Inl{{==}}, (Inr{{==}}, (Inr{{==}}, (Inl{{==}}, (Inr{{==}}, (bit(U32.is_lt(U32.shln(1, 0n), w)), (bit(U32.is_lt(U32.shln(1, 1n), w)), (bit(U32.is_lt(U32.shln(1, 2n), w)), (bit(U32.is_lt(U32.shln(1, 3n), w)), (bit(U32.is_lt(U32.shln(1, 4n), w)), (bit(U32.is_lt(U32.shln(1, 5n), w)), (Inr{{==}}, (Inr{{==}}, (Inl{{==}}, (Inr{{==}}, (Inl{{==}}, (Inr{{==}}, Unit{})))))))))))))))))))))

# The zones
# ---------

def Zoned(+two: Nat, +b: Bool, +w: U32, +t: T.Touch) -> Data:
  Yes(Zo.Zones.have(D.Zones(0n, C.Row(C.Control(two, b, w), 0, 0n)), t))

def in.own(+two: Nat, +b: Bool, +w: U32, +v: Bool, +i: U32, +h: Co.Has(C.Slice(0n, two, b, w), U32.to_nat(i), 1n)) -> Zoned(two, b, w, T.Touch{v, 0, i}):
  C.word(C.Control(two, b, w), 0, 0n, U32.to_nat(i), 0n, v, i, {==}, Co.may(C.Who(C.Control(two, b, w), U32.to_nat(i)), 0n, v, Co.there(0n, two, b, w, U32.to_nat(i), 1n, {==}, h)))

def in.all(+two: Nat, +b: Bool, +w: U32, +i: U32, +h: Co.Has(C.Slice(0n, two, b, w), U32.to_nat(i), 0n)) -> Zoned(two, b, w, T.Touch{False{}, 0, i}):
  C.word(C.Control(two, b, w), 0, 0n, U32.to_nat(i), 0n, False{}, i, {==},
    (%Equal.sym(Maybe<&2, Nat>, C.Who(C.Control(two, b, w), U32.to_nat(i)), Some{0n}, Co.there(0n, two, b, w, U32.to_nat(i), 0n, {==}, h)) : Yes(C.Maybe.may(_, 0n, False{})); {==}))

def regs.in(+two: Nat, +b: Bool, +w: U32, +j: Nat, +who: Nat, +h: Co.Has(C.Regs(0n, two), j, who)) -> Co.Has(C.Slice(0n, two, b, w), j, who):
  C.within(C.Regs(0n, two), C.Links(0n, b, w), j, who, h)

def link.in(+two: Nat, +b: Bool, +w: U32, +j: Nat, +who: Nat, +le: Yes(Nat.is_le(Co.Rel(two), j)), +h: Co.Has(C.Links(0n, b, w), Nat.sub(j, Co.Rel(two)), who)) -> Co.Has(C.Slice(0n, two, b, w), j, who):
  %K.le.sub(Co.Rel(two), j, le) : Co.Has(C.Slice(0n, two, b, w), _, who)
  Co.link.there(0n, two, b, w, Nat.sub(j, Co.Rel(two)), who, h)

def one.in(+two: Nat, +b: Bool, +w: U32, +i: U32, h: One(C.Slice(0n, two, b, w), U32.to_nat(i))) -> Zoned(two, b, w, T.Touch{False{}, 0, i}):
  match h:
    case Inl{+a}:
      in.all(two, b, w, i, a)
    case Inr{+a}:
      in.own(two, b, w, False{}, i, a)

def one.regs(+two: Nat, +b: Bool, +w: U32, +j: Nat, h: One(C.Regs(0n, two), j)) -> One(C.Slice(0n, two, b, w), j):
  match h:
    case Inl{+a}:
      Inl{regs.in(two, b, w, j, 0n, a)}
    case Inr{+a}:
      Inr{regs.in(two, b, w, j, 1n, a)}

def one.links(+two: Nat, +b: Bool, +w: U32, +j: Nat, +le: Yes(Nat.is_le(Co.Rel(two), j)), h: One(C.Links(0n, b, w), Nat.sub(j, Co.Rel(two)))) -> One(C.Slice(0n, two, b, w), j):
  match h:
    case Inl{+a}:
      Inl{link.in(two, b, w, j, 0n, le, a)}
    case Inr{+a}:
      Inr{link.in(two, b, w, j, 1n, le, a)}

# each word of the slice is of the first lane, or nobody writes it
def slice.of(x: Bool, +two: Nat, +b: Bool, +w: U32, +j: Nat, +ex: {Nat.is_lt(j, Co.Rel(two)) == x : Bool}, +h: Yes(Nat.is_lt(j, Nat.add(Co.Rel(two), 128n)))) -> One(C.Slice(0n, two, b, w), j):
  match x:
    case True{}:
      one.regs(two, b, w, j, low(C.Regs(0n, two), j, (%Equal.sym(Nat, C.Len(C.Regs(0n, two)), Co.Rel(two), Co.regs.len(0n, two)) : Yes(Nat.is_lt(j, _)); ex), (Inr{{==}}, (Inl{{==}}, (Inr{{==}}, Unit{})))))
    case False{}:
      one.links(two, b, w, j, K.lt.not(j, Co.Rel(two), ex), low(C.Links(0n, b, w), Nat.sub(j, Co.Rel(two)), (%Equal.sym(Nat, C.Len(C.Links(0n, b, w)), 128n, Co.links.len(0n, b, w)) : Yes(Nat.is_lt(Nat.sub(j, Co.Rel(two)), _)); behind(j, Co.Rel(two), 128n, h, ex)), links.low(b, w)))

def word(v: Bool, +two: Nat, +b: Bool, +w: U32, +i: U32, h: Yes(Word.may(v, two, U32.to_nat(i)))) -> Zoned(two, b, w, T.Touch{v, 0, i}):
  match v:
    case True{}:
      +j = U32.to_nat(i)
      Bo.or.case(Nat.is_lt(j, Co.Rel(two)) && Bool.not(C.Common(j)), Nat.is_le(Co.Rel(two), j) && Link.free(Nat.sub(j, Co.Rel(two))), Zoned(two, b, w, T.Touch{True{}, 0, i}), h,
        +g => in.own(two, b, w, True{}, i, regs.in(two, b, w, j, 1n, reg(j, two, K.and.l(Nat.is_lt(j, Co.Rel(two)), Bool.not(C.Common(j)), g), K.and.r(Nat.is_lt(j, Co.Rel(two)), Bool.not(C.Common(j)), g)))),
        +g => in.own(two, b, w, True{}, i, link.in(two, b, w, j, 1n, K.and.l(Nat.is_le(Co.Rel(two), j), Link.free(Nat.sub(j, Co.Rel(two))), g), free(Nat.sub(j, Co.Rel(two)), b, w, K.and.r(Nat.is_le(Co.Rel(two), j), Link.free(Nat.sub(j, Co.Rel(two))), g)))))
    case False{}:
      one.in(two, b, w, i, slice.of(Nat.is_lt(U32.to_nat(i), Co.Rel(two)), two, b, w, U32.to_nat(i), {==}, h))

# The view of the first lane
# --------------------------

# the slice of the first lane starts at 0, so its turn touches the same words in all buffers
def moved(ts: T.Touches(), +two: Nat, f: Zn.All.fair(ts), h: Yes(Touches.may(two, ts))) -> Yes(Touches.may(two, Sl.Moved(ts, 0))):
  match ts f:
    case Nil{} _:
      {==}
    case Con{T.Touch{+v, +b, +i}, +rest} Tuple{+a, more}:
      +h0 = h
      +k = K.and.l(Sc.Buffer.is_known(b), Bool.not(v) || Bool.not(U32.is_eq(b, 3)), a)
      %Equal.sym(U32, Sc.Slot(b, 0, i), i, Fv.slot(b, i, k)) : Yes(Touches.may(two, Con{T.Touch{v, b, _}, Sl.Moved(rest, 0)}))
      K.and.i(Touch.may(two, T.Touch{v, b, i}), Touches.may(two, Sl.Moved(rest, 0)), K.and.l(Touch.may(two, T.Touch{v, b, i}), Touches.may(two, rest), h0), moved(rest, two, more, K.and.r(Touch.may(two, T.Touch{v, b, i}), Touches.may(two, rest), h0)))
