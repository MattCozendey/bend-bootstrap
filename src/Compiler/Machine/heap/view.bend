# compiler: layer B3, the proofs of the view laws of heap/spec.bend
# =================================================================
#
# One def per law (the view (V.tm), its footprint (V.cells) and agreement
# (Agree)). A body that is ?TODO is open.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Program/impl.bend as Pg
import ../../need_big.bend as N
import ../../Cir/impl.bend as Cr
import ../impl.bend as Mc
import ../shared.bend as K
import ../logic/spec.bend as Lg
import ../header/spec.bend as Hs
import ../canon/spec.bend as C
import ../am/spec.bend as A
import ./spec.bend as Hp
import ../logic/impl.bend as LgP
import ../header/impl.bend as HsP
import ../canon/impl.bend as CP
import ../am/impl.bend as AP

# Kit: Bool, Nat, Maybe, U32
# --------------------------

def view.nat.add_0(+a: Nat) -> {Nat.add(a, 0n) == a : Nat}:
  N.add_zero(a)

def view.nat.add_1(+a: Nat) -> {Nat.add(a, 1n) == 1n+a : Nat}:
  Equal.trans(Nat, Nat.add(a, 1n), 1n+Nat.add(a, 0n), 1n+a, N.add_succ_r(a, 0n),
    Equal.cong(Nat, Nat, z => 1n+z, Nat.add(a, 0n), a, N.add_zero(a)))

def view.nat.add_2(+a: Nat) -> {Nat.add(a, 2n) == 2n+a : Nat}:
  Equal.trans(Nat, Nat.add(a, 2n), 1n+Nat.add(a, 1n), 2n+a, N.add_succ_r(a, 1n),
    Equal.cong(Nat, Nat, z => 1n+z, Nat.add(a, 1n), 1n+a, view.nat.add_1(a)))

def view.nat.le_refl(+a: Nat) -> {Nat.is_le(a, a) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      view.nat.le_refl(p)

def view.nat.lt_le(a: Nat, +b: Nat, +c: Nat, +h1: {Nat.is_lt(a, b) == True{} : Bool}, +h2: {Nat.is_le(b, c) == True{} : Bool}) ->
  {Nat.is_lt(a, c) == True{} : Bool}:
  match a b c:
    case 0n 0n _:
      K.bool.ff({Nat.is_lt(0n, c) == True{} : Bool}, h1)
    case 1n+p 0n _:
      K.bool.ff({Nat.is_lt(1n+p, c) == True{} : Bool}, h1)
    case 0n 1n+q 0n:
      K.bool.ff({Nat.is_lt(0n, 0n) == True{} : Bool}, h2)
    case 0n 1n+q 1n+r:
      {==}
    case 1n+p 1n+q 0n:
      K.bool.ff({Nat.is_lt(1n+p, 0n) == True{} : Bool}, h2)
    case 1n+p 1n+q 1n+r:
      view.nat.lt_le(p, q, r, h1, h2)

def view.nat.le_add_r(+a: Nat, +b: Nat, +k: Nat, +h: {Nat.is_le(a, b) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(a, k), Nat.add(b, k)) == True{} : Bool}:
  match a b:
    case 0n 0n:
      view.nat.le_refl(k)
    case 0n 1n+q:
      match k:
        case 0n:
          %Equal.sym(Nat, Nat.add(1n+q, 0n), 1n+q, N.add_zero(1n+q)) : {Nat.is_le(0n, _) == True{} : Bool}
          {==}
        case 1n+r:
          %Equal.sym(Nat, Nat.add(1n+q, 1n+r), 1n+Nat.add(1n+q, r), N.add_succ_r(1n+q, r)) : {Nat.is_le(1n+r, _) == True{} : Bool}
          view.nat.le_add_r(0n, 1n+q, r, {==})
    case 1n+p 0n:
      K.bool.ff({Nat.is_le(Nat.add(1n+p, k), Nat.add(0n, k)) == True{} : Bool}, h)
    case 1n+p 1n+q:
      view.nat.le_add_r(p, q, k, h)

def view.nat.lt_self(+a: Nat) -> {Nat.is_lt(a, a) == False{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      view.nat.lt_self(p)

def view.maybe.absurd(-A: Data, -G: Type, -x: A, +e: {None{} == Some{x} : Maybe<&2, A>}) -> G:
  Empty.absurd(G, (%e : K.maybe.T(A, _); Unit{}))

def view.maybe.get(-A: Data, +d: A, m: Maybe<&2, A>) -> A:
  match m:
    case None{}:
      d
    case Some{x}:
      x

def view.maybe.inj(-A: Data, +a: A, +b: A, +e: {Some{a} == Some{b} : Maybe<&2, A>}) -> {a == b : A}:
  Equal.cong(Maybe<&2, A>, A, m => view.maybe.get(A, a, m), Some{a}, Some{b}, e)

def view.bool.and3_1(+a: Bool, +b: Bool, -c: Bool, +h: {Bool.and(Bool.and(a, b), c) == True{} : Bool}) -> {a == True{} : Bool}:
  K.bool.and_l(a, b, K.bool.and_l(Bool.and(a, b), c, h))

def view.bool.and3_2(+a: Bool, +b: Bool, -c: Bool, +h: {Bool.and(Bool.and(a, b), c) == True{} : Bool}) -> {b == True{} : Bool}:
  K.bool.and_r(a, b, K.bool.and_l(Bool.and(a, b), c, h))

def view.bool.and3_3(+a: Bool, +b: Bool, -c: Bool, +h: {Bool.and(Bool.and(a, b), c) == True{} : Bool}) -> {c == True{} : Bool}:
  K.bool.and_r(Bool.and(a, b), c, h)

def view.bool.and3_i(+a: Bool, +b: Bool, -c: Bool, +ha: {a == True{} : Bool}, +hb: {b == True{} : Bool},
  +hc: {c == True{} : Bool}) -> {Bool.and(Bool.and(a, b), c) == True{} : Bool}:
  K.bool.and_i(Bool.and(a, b), c, K.bool.and_i(a, b, ha, hb), hc)

# Agree helpers and laws
# ----------------------

def agree.fin.tt(c: Cmp) -> {Cmp.is_eq(Word.cmp.fin(True{}, True{}, c)) == Cmp.is_eq(c) : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def agree.fin.ft(c: Cmp) -> {Cmp.is_eq(Word.cmp.fin(False{}, True{}, c)) == False{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def agree.word.cmp.refl(+n: Nat, +w: Word(n)) -> {Cmp.is_eq(Word.cmp(n, w, w)) == True{} : Bool}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+p:
      match w:
        case WCon{False{}, +t}:
          Equal.trans(Bool, Cmp.is_eq(Word.cmp.fin(False{}, False{}, Word.cmp(p, t, t))),
            Cmp.is_eq(Word.cmp(p, t, t)), True{}, K.cmp.fin_ff(Word.cmp(p, t, t)), agree.word.cmp.refl(p, t))
        case WCon{True{}, +t}:
          Equal.trans(Bool, Cmp.is_eq(Word.cmp.fin(True{}, True{}, Word.cmp(p, t, t))),
            Cmp.is_eq(Word.cmp(p, t, t)), True{}, agree.fin.tt(Word.cmp(p, t, t)), agree.word.cmp.refl(p, t))

def agree.word.cmp.eq(+n: Nat, +a: Word(n), +b: Word(n), h: {Cmp.is_eq(Word.cmp(n, a, b)) == True{} : Bool}) -> {a == b : Word(n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+p:
      match a b:
        case WCon{False{}, +at} WCon{False{}, +bt}:
          +ht = Equal.trans(Bool, Cmp.is_eq(Word.cmp(p, at, bt)), Cmp.is_eq(Word.cmp.fin(False{}, False{}, Word.cmp(p, at, bt))),
            True{}, Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(False{}, False{}, Word.cmp(p, at, bt))), Cmp.is_eq(Word.cmp(p, at, bt)),
              K.cmp.fin_ff(Word.cmp(p, at, bt))), h)
          Equal.cong(Word(p), Word(1n+p), t => WCon{False{}, t}, at, bt, agree.word.cmp.eq(p, at, bt, ht))
        case WCon{True{}, +at} WCon{True{}, +bt}:
          +ht = Equal.trans(Bool, Cmp.is_eq(Word.cmp(p, at, bt)), Cmp.is_eq(Word.cmp.fin(True{}, True{}, Word.cmp(p, at, bt))),
            True{}, Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(True{}, True{}, Word.cmp(p, at, bt))), Cmp.is_eq(Word.cmp(p, at, bt)),
              agree.fin.tt(Word.cmp(p, at, bt))), h)
          Equal.cong(Word(p), Word(1n+p), t => WCon{True{}, t}, at, bt, agree.word.cmp.eq(p, at, bt, ht))
        case WCon{False{}, at} WCon{True{}, bt}:
          K.bool.ff({WCon{False{}, at} == WCon{True{}, bt} : Word(1n+p)}, Equal.trans(Bool, False{}, Cmp.is_eq(Word.cmp.fin(False{}, True{}, Word.cmp(p, at, bt))), True{},
            Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(False{}, True{}, Word.cmp(p, at, bt))), False{}, agree.fin.ft(Word.cmp(p, at, bt))), h))
        case WCon{True{}, at} WCon{False{}, bt}:
          K.bool.ff({WCon{True{}, at} == WCon{False{}, bt} : Word(1n+p)}, Equal.trans(Bool, False{}, Cmp.is_eq(Word.cmp.fin(True{}, False{}, Word.cmp(p, at, bt))), True{},
            Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(True{}, False{}, Word.cmp(p, at, bt))), False{}, K.cmp.fin_tf(Word.cmp(p, at, bt))), h))

def agree.u32.cmp.eq(+a: U32, +b: U32, h: {U32.is_eq(a, b) == True{} : Bool}) -> {a == b : U32}:
  match a b:
    case U32{+aw} U32{+bw}:
      Equal.cong(Word(32n), U32, w => U32{w}, aw, bw, agree.word.cmp.eq(32n, aw, bw, h))

def agree.u32.eq.refl(+a: U32) -> {U32.is_eq(a, a) == True{} : Bool}:
  match a:
    case U32{+w}:
      agree.word.cmp.refl(32n, w)

def agree.u32.eq.of(+a: U32, +b: U32, e: {a == b : U32}) -> {U32.is_eq(a, b) == True{} : Bool}:
  %e : {U32.is_eq(a, _) == True{} : Bool}
  agree.u32.eq.refl(a)

def agree.u32.eq.false_sym(+a: U32, +b: U32, +h: {U32.is_eq(a, b) == False{} : Bool}) -> {U32.is_eq(b, a) == False{} : Bool}:
  K.bool.case(U32.is_eq(b, a), {U32.is_eq(b, a) == False{} : Bool},
    ht =>
      +ba = agree.u32.cmp.eq(b, a, ht)
      K.bool.tf2({U32.is_eq(b, a) == False{} : Bool}, U32.is_eq(a, b),
        agree.u32.eq.of(a, b, Equal.sym(U32, b, a, ba)), h),
    hf => hf)

def view.u32.to_nat_inj.go(c: Cmp, +a: U32, +b: U32, +ec: {U32.cmp(a, b) == c : Cmp},
  rel: N.Rel(c, U32.to_nat(a), U32.to_nat(b)), +e: {U32.to_nat(a) == U32.to_nat(b) : Nat}) -> {a == b : U32}:
  match c:
    case LT{}:
      Empty.absurd({a == b : U32}, N.not_succ_le(U32.to_nat(a),
        (%Equal.sym(Nat, U32.to_nat(a), U32.to_nat(b), e) : N.Le(1n+U32.to_nat(a), _); rel)))
    case EQ{}:
      agree.u32.cmp.eq(a, b, Equal.cong(Cmp, Bool, z => Cmp.is_eq(z), U32.cmp(a, b), EQ{}, ec))
    case GT{}:
      Empty.absurd({a == b : U32}, N.not_succ_le(U32.to_nat(b),
        (%e : N.Le(1n+U32.to_nat(b), _); rel)))

def view.u32.to_nat_inj(+a: U32, +b: U32, +e: {U32.to_nat(a) == U32.to_nat(b) : Nat}) -> {a == b : U32}:
  view.u32.to_nat_inj.go(U32.cmp(a, b), a, b, {==}, N.U32.rel(a, b), e)

def agree.or.head.false(a: Bool, -b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case False{}:
      {==}
    case True{}:
      K.bool.tf({True{} == False{} : Bool}, h)

def agree.or.tail.false(a: Bool, -b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case False{}:
      h
    case True{}:
      K.bool.tf({b == False{} : Bool}, h)

def agree.mem.head.false(+c: U32, +rest: List<&2, U32>, +o: U32,
  h: {K.Mem(Con{c, rest}, o) == False{} : Bool}) -> {U32.is_eq(c, o) == False{} : Bool}:
  agree.or.head.false(U32.is_eq(c, o), K.Mem(rest, o), h)

def agree.mem.tail.false(+c: U32, +rest: List<&2, U32>, +o: U32,
  h: {K.Mem(Con{c, rest}, o) == False{} : Bool}) -> {K.Mem(rest, o) == False{} : Bool}:
  agree.or.tail.false(U32.is_eq(c, o), K.Mem(rest, o), h)

def agree.same.refl(+m: Cr.Cir.Cells, +c: U32) -> {Hp.V.same(m, m, c) == True{} : Bool}:
  +h02 = K.bool.and_i(U32.is_eq(Hp.Fd(0n, m, c), Hp.Fd(0n, m, c)), U32.is_eq(Hp.Fd(2n, m, c), Hp.Fd(2n, m, c)),
    agree.u32.eq.refl(Hp.Fd(0n, m, c)), agree.u32.eq.refl(Hp.Fd(2n, m, c)))
  +h023 = K.bool.and_i(Bool.and(U32.is_eq(Hp.Fd(0n, m, c), Hp.Fd(0n, m, c)), U32.is_eq(Hp.Fd(2n, m, c), Hp.Fd(2n, m, c))),
    U32.is_eq(Hp.Fd(3n, m, c), Hp.Fd(3n, m, c)), h02, agree.u32.eq.refl(Hp.Fd(3n, m, c)))
  K.bool.and_i(Bool.and(Bool.and(U32.is_eq(Hp.Fd(0n, m, c), Hp.Fd(0n, m, c)), U32.is_eq(Hp.Fd(2n, m, c), Hp.Fd(2n, m, c))),
    U32.is_eq(Hp.Fd(3n, m, c), Hp.Fd(3n, m, c))), U32.is_eq(Hp.Fd(4n, m, c), Hp.Fd(4n, m, c)), h023,
    agree.u32.eq.refl(Hp.Fd(4n, m, c)))

def agree.same.of_cell(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32,
  +e: {Cr.Cir.Cells.get(m2, c) == Cr.Cir.Cells.get(m, c) : Cr.Cir.Cell}) -> {Hp.V.same(m, m2, c) == True{} : Bool}:
  %Equal.sym(Cr.Cir.Cell, Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(m, c), e) :
    {Bool.and(Bool.and(Bool.and(U32.is_eq(Cr.Cir.Cell.get(0n, _), Hp.Fd(0n, m, c)),
      U32.is_eq(Cr.Cir.Cell.get(2n, _), Hp.Fd(2n, m, c))),
      U32.is_eq(Cr.Cir.Cell.get(3n, _), Hp.Fd(3n, m, c))),
      U32.is_eq(Cr.Cir.Cell.get(4n, _), Hp.Fd(4n, m, c))) == True{} : Bool}
  agree.same.refl(m, c)

def agree.same.f0(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +h: {Hp.V.same(m, m2, c) == True{} : Bool}) ->
  {Hp.Fd(0n, m2, c) == Hp.Fd(0n, m, c) : U32}:
  agree.u32.cmp.eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c),
    K.bool.and_l(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)), U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)),
      view.bool.and3_1(Bool.and(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)), U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c))),
        U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)), U32.is_eq(Hp.Fd(4n, m2, c), Hp.Fd(4n, m, c)), h)))

def agree.same.f2(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +h: {Hp.V.same(m, m2, c) == True{} : Bool}) ->
  {Hp.Fd(2n, m2, c) == Hp.Fd(2n, m, c) : U32}:
  agree.u32.cmp.eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c),
    K.bool.and_r(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)), U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)),
      view.bool.and3_1(Bool.and(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)), U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c))),
        U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)), U32.is_eq(Hp.Fd(4n, m2, c), Hp.Fd(4n, m, c)), h)))

def agree.same.f3(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +h: {Hp.V.same(m, m2, c) == True{} : Bool}) ->
  {Hp.Fd(3n, m2, c) == Hp.Fd(3n, m, c) : U32}:
  agree.u32.cmp.eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c),
    view.bool.and3_2(Bool.and(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)), U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c))),
      U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)), U32.is_eq(Hp.Fd(4n, m2, c), Hp.Fd(4n, m, c)), h))

def agree.same.f4(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +h: {Hp.V.same(m, m2, c) == True{} : Bool}) ->
  {Hp.Fd(4n, m2, c) == Hp.Fd(4n, m, c) : U32}:
  agree.u32.cmp.eq(Hp.Fd(4n, m2, c), Hp.Fd(4n, m, c),
    view.bool.and3_3(Bool.and(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)), U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c))),
      U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)), U32.is_eq(Hp.Fd(4n, m2, c), Hp.Fd(4n, m, c)), h))

def agree.same.trans(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +m3: Cr.Cir.Cells, +c: U32,
  +a: {Hp.V.same(m, m2, c) == True{} : Bool}, +b: {Hp.V.same(m2, m3, c) == True{} : Bool}) ->
  {Hp.V.same(m, m3, c) == True{} : Bool}:
  +e0 = agree.u32.eq.of(Hp.Fd(0n, m3, c), Hp.Fd(0n, m, c),
    Equal.trans(U32, Hp.Fd(0n, m3, c), Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), agree.same.f0(m2, m3, c, b), agree.same.f0(m, m2, c, a)))
  +e2 = agree.u32.eq.of(Hp.Fd(2n, m3, c), Hp.Fd(2n, m, c),
    Equal.trans(U32, Hp.Fd(2n, m3, c), Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c), agree.same.f2(m2, m3, c, b), agree.same.f2(m, m2, c, a)))
  +e3 = agree.u32.eq.of(Hp.Fd(3n, m3, c), Hp.Fd(3n, m, c),
    Equal.trans(U32, Hp.Fd(3n, m3, c), Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c), agree.same.f3(m2, m3, c, b), agree.same.f3(m, m2, c, a)))
  +e4 = agree.u32.eq.of(Hp.Fd(4n, m3, c), Hp.Fd(4n, m, c),
    Equal.trans(U32, Hp.Fd(4n, m3, c), Hp.Fd(4n, m2, c), Hp.Fd(4n, m, c), agree.same.f4(m2, m3, c, b), agree.same.f4(m, m2, c, a)))
  view.bool.and3_i(Bool.and(U32.is_eq(Hp.Fd(0n, m3, c), Hp.Fd(0n, m, c)), U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m, c))),
    U32.is_eq(Hp.Fd(3n, m3, c), Hp.Fd(3n, m, c)), U32.is_eq(Hp.Fd(4n, m3, c), Hp.Fd(4n, m, c)),
    K.bool.and_i(U32.is_eq(Hp.Fd(0n, m3, c), Hp.Fd(0n, m, c)), U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m, c)), e0, e2), e3, e4)

def agree.store1.field(same: Bool, +m: Cr.Cir.Cells, +o: U32, +c: U32, +v: U32, +k: Nat,
  +eq: {U32.is_eq(o, c) == same : Bool}, field: {Cr.Cir.Cell.get(k, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v)) == Cr.Cir.Cell.get(k, Cr.Cir.Cells.get(m, o)) : U32}) ->
  {U32.is_eq(Hp.Fd(k, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v)), c), Hp.Fd(k, m, c)) == True{} : Bool}:
  match same:
    case True{}:
      +hidx = agree.u32.cmp.eq(o, c, eq)
      +hread = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v)), c),
        Bool.pick(Cr.Cir.Cell, U32.is_eq(o, c), Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v), Cr.Cir.Cells.get(m, c)),
        Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v), Lg.cells.get_set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v), c),
        Equal.cong(Bool, Cr.Cir.Cell, b => Bool.pick(Cr.Cir.Cell, b, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v), Cr.Cir.Cells.get(m, c)),
          U32.is_eq(o, c), same, eq))
      +hfield = Equal.cong(Cr.Cir.Cell, U32, cell => Cr.Cir.Cell.get(k, cell),
        Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v)), c),
        Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v), hread)
      +hvalue = Equal.trans(U32,
        Hp.Fd(k, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v)), c),
        Cr.Cir.Cell.get(k, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v)), Hp.Fd(k, m, c), hfield,
        Equal.trans(U32, Cr.Cir.Cell.get(k, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v)), Cr.Cir.Cell.get(k, Cr.Cir.Cells.get(m, o)), Hp.Fd(k, m, c),
          field, Equal.cong(U32, U32, z => Cr.Cir.Cell.get(k, Cr.Cir.Cells.get(m, z)), o, c, hidx)))
      Equal.trans(Bool,
        U32.is_eq(Hp.Fd(k, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v)), c), Hp.Fd(k, m, c)),
        U32.is_eq(Hp.Fd(k, m, c), Hp.Fd(k, m, c)), True{},
        Equal.cong(U32, Bool, z => U32.is_eq(z, Hp.Fd(k, m, c)),
          Hp.Fd(k, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v)), c), Hp.Fd(k, m, c), hvalue),
        agree.u32.eq.refl(Hp.Fd(k, m, c)))
    case False{}:
      +hread = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v)), c),
        Bool.pick(Cr.Cir.Cell, U32.is_eq(o, c), Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v), Cr.Cir.Cells.get(m, c)),
        Cr.Cir.Cells.get(m, c), Lg.cells.get_set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v), c),
        Equal.cong(Bool, Cr.Cir.Cell, b => Bool.pick(Cr.Cir.Cell, b, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v), Cr.Cir.Cells.get(m, c)),
          U32.is_eq(o, c), same, eq))
      +hvalue = Equal.cong(Cr.Cir.Cell, U32, cell => Cr.Cir.Cell.get(k, cell),
        Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v)), c),
        Cr.Cir.Cells.get(m, c), hread)
      Equal.trans(Bool,
        U32.is_eq(Hp.Fd(k, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v)), c), Hp.Fd(k, m, c)),
        U32.is_eq(Hp.Fd(k, m, c), Hp.Fd(k, m, c)), True{},
        Equal.cong(U32, Bool, z => U32.is_eq(z, Hp.Fd(k, m, c)),
          Hp.Fd(k, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v)), c), Hp.Fd(k, m, c), hvalue),
        agree.u32.eq.refl(Hp.Fd(k, m, c)))

def Hp.agree.store1(cs, m, o, v):
  match cs:
    case Nil{}:
      {==}
    case Con{c, rest}:
      +e0 = agree.store1.field(U32.is_eq(o, c), m, o, c, v, 0n, {==}, Lg.cell.get_set(1n, Cr.Cir.Cells.get(m, o), v, 0n, {==}, {==}))
      +e2 = agree.store1.field(U32.is_eq(o, c), m, o, c, v, 2n, {==}, Lg.cell.get_set(1n, Cr.Cir.Cells.get(m, o), v, 2n, {==}, {==}))
      +e3 = agree.store1.field(U32.is_eq(o, c), m, o, c, v, 3n, {==}, Lg.cell.get_set(1n, Cr.Cir.Cells.get(m, o), v, 3n, {==}, {==}))
      +e4 = agree.store1.field(U32.is_eq(o, c), m, o, c, v, 4n, {==}, Lg.cell.get_set(1n, Cr.Cir.Cells.get(m, o), v, 4n, {==}, {==}))
      +h02 = K.bool.and_i(U32.is_eq(Hp.Fd(0n, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v)), c), Hp.Fd(0n, m, c)),
        U32.is_eq(Hp.Fd(2n, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v)), c), Hp.Fd(2n, m, c)), e0, e2)
      +h023 = K.bool.and_i(Bool.and(U32.is_eq(Hp.Fd(0n, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v)), c), Hp.Fd(0n, m, c)),
        U32.is_eq(Hp.Fd(2n, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v)), c), Hp.Fd(2n, m, c))),
        U32.is_eq(Hp.Fd(3n, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v)), c), Hp.Fd(3n, m, c)), h02, e3)
      +hsame = K.bool.and_i(Bool.and(Bool.and(U32.is_eq(Hp.Fd(0n, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v)), c), Hp.Fd(0n, m, c)),
        U32.is_eq(Hp.Fd(2n, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v)), c), Hp.Fd(2n, m, c))),
        U32.is_eq(Hp.Fd(3n, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v)), c), Hp.Fd(3n, m, c))),
        U32.is_eq(Hp.Fd(4n, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v)), c), Hp.Fd(4n, m, c)), h023, e4)
      K.bool.and_i(Hp.V.same(m, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v)), c), Hp.Agree(rest, m, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v))),
        hsame, Hp.agree.store1(rest, m, o, v))

def Hp.agree.refl(cs, m):
  match cs:
    case Nil{}:
      {==}
    case Con{c, rest}:
      K.bool.and_i(Hp.V.same(m, m, c), Hp.Agree(rest, m, m), agree.same.refl(m, c), Hp.agree.refl(rest, m))

def Hp.agree.put(cs, m, o, v, n):
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +hne = agree.u32.eq.false_sym(c, o, agree.mem.head.false(c, rest, o, n))
      +hget = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, o, v), c),
        Bool.pick(Cr.Cir.Cell, U32.is_eq(o, c), v, Cr.Cir.Cells.get(m, c)), Cr.Cir.Cells.get(m, c),
        Lg.cells.get_set(m, o, v, c),
        Equal.cong(Bool, Cr.Cir.Cell, b => Bool.pick(Cr.Cir.Cell, b, v, Cr.Cir.Cells.get(m, c)), U32.is_eq(o, c), False{}, hne))
      K.bool.and_i(Hp.V.same(m, Cr.Cir.Cells.set(m, o, v), c), Hp.Agree(rest, m, Cr.Cir.Cells.set(m, o, v)),
        agree.same.of_cell(m, Cr.Cir.Cells.set(m, o, v), c, hget),
        Hp.agree.put(rest, m, o, v, agree.mem.tail.false(c, rest, o, n)))

def Hp.agree.store(cs, m, o, k, v, n):
  Hp.agree.put(cs, m, o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, o), v), n)

def Hp.agree.trans(cs, m, m2, m3, a, b):
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      K.bool.and_i(Hp.V.same(m, m3, c), Hp.Agree(rest, m, m3),
        agree.same.trans(m, m2, m3, c,
          K.bool.and_l(Hp.V.same(m, m2, c), Hp.Agree(rest, m, m2), a),
          K.bool.and_l(Hp.V.same(m2, m3, c), Hp.Agree(rest, m2, m3), b)),
        Hp.agree.trans(rest, m, m2, m3,
          K.bool.and_r(Hp.V.same(m, m2, c), Hp.Agree(rest, m, m2), a),
          K.bool.and_r(Hp.V.same(m2, m3, c), Hp.Agree(rest, m2, m3), b)))

def agree.append.l(xs: List<&2, U32>, +ys: List<&2, U32>, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +h: {Hp.Agree(List.append(&2, U32, xs, ys), m, m2) == True{} : Bool}) -> {Hp.Agree(xs, m, m2) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      K.bool.and_i(Hp.V.same(m, m2, c), Hp.Agree(rest, m, m2),
        K.bool.and_l(Hp.V.same(m, m2, c), Hp.Agree(List.append(&2, U32, rest, ys), m, m2), h),
        agree.append.l(rest, ys, m, m2,
          K.bool.and_r(Hp.V.same(m, m2, c), Hp.Agree(List.append(&2, U32, rest, ys), m, m2), h)))

def agree.append.r(xs: List<&2, U32>, +ys: List<&2, U32>, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +h: {Hp.Agree(List.append(&2, U32, xs, ys), m, m2) == True{} : Bool}) -> {Hp.Agree(ys, m, m2) == True{} : Bool}:
  match xs:
    case Nil{}:
      h
    case Con{+c, +rest}:
      agree.append.r(rest, ys, m, m2,
        K.bool.and_r(Hp.V.same(m, m2, c), Hp.Agree(List.append(&2, U32, rest, ys), m, m2), h))

def agree.app.l(+b: U32, +xs: List<&2, U32>, +ys: List<&2, U32>, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +hz: {U32.is_zero(b) == False{} : Bool}, +h: {Hp.Agree(Hp.V.app(b, xs, ys), m, m2) == True{} : Bool}) ->
  {Hp.Agree(xs, m, m2) == True{} : Bool}:
  agree.append.l(xs, ys, m, m2,
    (%hz : {Hp.Agree(Bool.pick(List<&2, U32>, _, ys, List.append(&2, U32, xs, ys)), m, m2) == True{} : Bool}; h))

def agree.app.r(+b: U32, +xs: List<&2, U32>, +ys: List<&2, U32>, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +h: {Hp.Agree(Hp.V.app(b, xs, ys), m, m2) == True{} : Bool}) -> {Hp.Agree(ys, m, m2) == True{} : Bool}:
  K.bool.case(U32.is_zero(b), {Hp.Agree(ys, m, m2) == True{} : Bool},
    ht => (%ht : {Hp.Agree(Bool.pick(List<&2, U32>, _, ys, List.append(&2, U32, xs, ys)), m, m2) == True{} : Bool}; h),
    hf => agree.append.r(xs, ys, m, m2,
      (%hf : {Hp.Agree(Bool.pick(List<&2, U32>, _, ys, List.append(&2, U32, xs, ys)), m, m2) == True{} : Bool}; h)))

# V.rc laws
# ---------

def view.rc.kid.eq(+b: U32, +r1: Bool, +r2: Bool,
  k: {U32.is_zero(b) == False{} : Bool} -> {r1 == r2 : Bool}) ->
  {Hp.V.rc.kid(b, r1) == Hp.V.rc.kid(b, r2) : Bool}:
  K.bool.case(U32.is_zero(b), {Hp.V.rc.kid(b, r1) == Hp.V.rc.kid(b, r2) : Bool},
    ht =>
      %Equal.sym(Bool, U32.is_zero(b), True{}, ht) : {Bool.or(_, r1) == Bool.or(_, r2) : Bool}
      {==},
    hf =>
      %Equal.sym(Bool, U32.is_zero(b), False{}, hf) : {Bool.or(_, r1) == Bool.or(_, r2) : Bool}
      k(hf))

def view.rc.kid.imp(+b: U32, +r1: Bool, +r2: Bool, +h: {Hp.V.rc.kid(b, r1) == True{} : Bool},
  k: {U32.is_zero(b) == False{} : Bool} -> {r1 == True{} : Bool} -> {r2 == True{} : Bool}) ->
  {Hp.V.rc.kid(b, r2) == True{} : Bool}:
  K.bool.case(U32.is_zero(b), {Hp.V.rc.kid(b, r2) == True{} : Bool},
    ht => K.bool.or_l(U32.is_zero(b), r2, ht),
    hf =>
      K.bool.or_r(U32.is_zero(b), r2, k(hf, (%hf : {Bool.or(_, r1) == True{} : Bool}; h))))

def view.rc_frame.go(+f: Nat, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +d: Nat,
  +e0: {Hp.Fd(0n, m2, c) == Hp.Fd(0n, m, c) : U32}, +e2: {Hp.Fd(2n, m2, c) == Hp.Fd(2n, m, c) : U32},
  +e3: {Hp.Fd(3n, m2, c) == Hp.Fd(3n, m, c) : U32}, +e4: {Hp.Fd(4n, m2, c) == Hp.Fd(4n, m, c) : U32},
  +ar: {Hp.Agree(Hp.V.app(U32.and(Hp.V.mask(m, c), 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
    Hp.V.app(U32.and(Hp.V.mask(m, c), 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
    Hp.V.app(U32.and(Hp.V.mask(m, c), 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []))), m, m2) == True{} : Bool},
  ih2: {Hp.Agree(Hp.V.cells(f, m, Hp.Fd(2n, m, c)), m, m2) == True{} : Bool} ->
    {Hp.V.rc(f, m2, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) == Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) : Bool},
  ih3: {Hp.Agree(Hp.V.cells(f, m, Hp.Fd(3n, m, c)), m, m2) == True{} : Bool} ->
    {Hp.V.rc(f, m2, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) : Bool},
  ih4: {Hp.Agree(Hp.V.cells(f, m, Hp.Fd(4n, m, c)), m, m2) == True{} : Bool} ->
    {Hp.V.rc(f, m2, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))) == Hp.V.rc(f, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))) : Bool}) ->
  {Hp.V.rc(1n+f, m2, c, d) == Hp.V.rc(1n+f, m, c, d) : Bool}:
  +etg = Equal.cong(U32, U32, z => U32.and(z, 63), Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), e0)
  +efv = Equal.cong(U32, U32, z => U32.shrn(z, 13n), Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), e0)
  +emk = Equal.cong(U32, U32, z => Bool.pick(U32, U32.is_ne(U32.and(z, Mc.F.build()), 0),
    U32.and(Hs.Tbl.mask(U32.and(z, 63)), U32.not(U32.shrn(U32.and(z, 57344), 13n))), Hs.Tbl.mask(U32.and(z, 63))),
    Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), e0)
  +mk = Hp.V.mask(m, c)
  +ar2 = agree.app.r(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
    Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])), m, m2, ar)
  +ar3 = agree.app.r(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
    Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []), m, m2, ar2)
  +k2 = view.rc.kid.eq(U32.and(mk, 1),
    Hp.V.rc(f, m2, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))),
    Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))),
    hz => ih2(agree.app.l(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
      Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])), m, m2, hz, ar)))
  +k3 = view.rc.kid.eq(U32.and(mk, 2),
    Hp.V.rc(f, m2, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))),
    Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))),
    hz => ih3(agree.app.l(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
      Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []), m, m2, hz, ar2)))
  +k4 = view.rc.kid.eq(U32.and(mk, 4),
    Hp.V.rc(f, m2, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))),
    Hp.V.rc(f, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))),
    hz => ih4(agree.app.l(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [], m, m2, hz, ar3)))
  %Equal.sym(U32, Hp.Tg(m2, c), Hp.Tg(m, c), etg) :
    {Bool.pick(Bool, U32.is_zero(_), U32.is_zero(Hp.Fv(m2, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m2, c)), d),
      Hp.V.rc.kid(U32.and(Hp.V.mask(m2, c), 1), Hp.V.rc(f, m2, Hp.Fd(2n, m2, c), Nat.add(d, Hs.Tbl.bind(_, 2n)))) &&
      Hp.V.rc.kid(U32.and(Hp.V.mask(m2, c), 2), Hp.V.rc(f, m2, Hp.Fd(3n, m2, c), Nat.add(d, Hs.Tbl.bind(_, 3n)))) &&
      Hp.V.rc.kid(U32.and(Hp.V.mask(m2, c), 4), Hp.V.rc(f, m2, Hp.Fd(4n, m2, c), Nat.add(d, Hs.Tbl.bind(_, 4n))))) == Hp.V.rc(1n+f, m, c, d) : Bool}
  %Equal.sym(U32, Hp.Fv(m2, c), Hp.Fv(m, c), efv) :
    {Bool.pick(Bool, U32.is_zero(Hp.Tg(m, c)), U32.is_zero(_) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m2, c)), d),
      Hp.V.rc.kid(U32.and(Hp.V.mask(m2, c), 1), Hp.V.rc(f, m2, Hp.Fd(2n, m2, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
      Hp.V.rc.kid(U32.and(Hp.V.mask(m2, c), 2), Hp.V.rc(f, m2, Hp.Fd(3n, m2, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) &&
      Hp.V.rc.kid(U32.and(Hp.V.mask(m2, c), 4), Hp.V.rc(f, m2, Hp.Fd(4n, m2, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))))) == Hp.V.rc(1n+f, m, c, d) : Bool}
  %Equal.sym(U32, Hp.V.mask(m2, c), mk, emk) :
    {Bool.pick(Bool, U32.is_zero(Hp.Tg(m, c)), U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m2, c)), d),
      Hp.V.rc.kid(U32.and(_, 1), Hp.V.rc(f, m2, Hp.Fd(2n, m2, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
      Hp.V.rc.kid(U32.and(_, 2), Hp.V.rc(f, m2, Hp.Fd(3n, m2, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) &&
      Hp.V.rc.kid(U32.and(_, 4), Hp.V.rc(f, m2, Hp.Fd(4n, m2, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))))) == Hp.V.rc(1n+f, m, c, d) : Bool}
  %Equal.sym(U32, Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c), e2) :
    {Bool.pick(Bool, U32.is_zero(Hp.Tg(m, c)), U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(_), d),
      Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(f, m2, _, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
      Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(f, m2, Hp.Fd(3n, m2, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) &&
      Hp.V.rc.kid(U32.and(mk, 4), Hp.V.rc(f, m2, Hp.Fd(4n, m2, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))))) == Hp.V.rc(1n+f, m, c, d) : Bool}
  %Equal.sym(U32, Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c), e3) :
    {Bool.pick(Bool, U32.is_zero(Hp.Tg(m, c)), U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d),
      Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(f, m2, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
      Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(f, m2, _, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) &&
      Hp.V.rc.kid(U32.and(mk, 4), Hp.V.rc(f, m2, Hp.Fd(4n, m2, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))))) == Hp.V.rc(1n+f, m, c, d) : Bool}
  %Equal.sym(U32, Hp.Fd(4n, m2, c), Hp.Fd(4n, m, c), e4) :
    {Bool.pick(Bool, U32.is_zero(Hp.Tg(m, c)), U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d),
      Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(f, m2, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
      Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(f, m2, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) &&
      Hp.V.rc.kid(U32.and(mk, 4), Hp.V.rc(f, m2, _, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))))) == Hp.V.rc(1n+f, m, c, d) : Bool}
  %Equal.sym(Bool, Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(f, m2, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))),
    Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))), k2) :
    {Bool.pick(Bool, U32.is_zero(Hp.Tg(m, c)), U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d),
      _ &&
      Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(f, m2, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) &&
      Hp.V.rc.kid(U32.and(mk, 4), Hp.V.rc(f, m2, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))))) == Hp.V.rc(1n+f, m, c, d) : Bool}
  %Equal.sym(Bool, Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(f, m2, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))),
    Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))), k3) :
    {Bool.pick(Bool, U32.is_zero(Hp.Tg(m, c)), U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d),
      Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
      _ &&
      Hp.V.rc.kid(U32.and(mk, 4), Hp.V.rc(f, m2, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))))) == Hp.V.rc(1n+f, m, c, d) : Bool}
  %Equal.sym(Bool, Hp.V.rc.kid(U32.and(mk, 4), Hp.V.rc(f, m2, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n)))),
    Hp.V.rc.kid(U32.and(mk, 4), Hp.V.rc(f, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n)))), k4) :
    {Bool.pick(Bool, U32.is_zero(Hp.Tg(m, c)), U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d),
      Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
      Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) &&
      _) == Hp.V.rc(1n+f, m, c, d) : Bool}
  {==}

def Hp.view.rc_frame(g, m, m2, c, d, a):
  match g:
    case 0n:
      {==}
    case 1n+f:
      +mk = Hp.V.mask(m, c)
      +rest = Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
        Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
        Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])))
      +hs = K.bool.and_l(Hp.V.same(m, m2, c), Hp.Agree(rest, m, m2), a)
      +ar = K.bool.and_r(Hp.V.same(m, m2, c), Hp.Agree(rest, m, m2), a)
      view.rc_frame.go(f, m, m2, c, d,
        agree.same.f0(m, m2, c, hs), agree.same.f2(m, m2, c, hs), agree.same.f3(m, m2, c, hs), agree.same.f4(m, m2, c, hs), ar,
        a2 => Hp.view.rc_frame(f, m, m2, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), a2),
        a3 => Hp.view.rc_frame(f, m, m2, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), a3),
        a4 => Hp.view.rc_frame(f, m, m2, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n)), a4))

def Hp.view.rc_more(g, h, m, c, d, r):
  match g:
    case 0n:
      K.bool.ff({Hp.V.rc(Nat.add(0n, h), m, c, d) == True{} : Bool}, r)
    case 1n+f:
      K.bool.case(U32.is_zero(Hp.Tg(m, c)), {Hp.V.rc(1n+Nat.add(f, h), m, c, d) == True{} : Bool},
        ht =>
          %Equal.sym(Bool, U32.is_zero(Hp.Tg(m, c)), True{}, ht) :
            {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d),
              Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 1), Hp.V.rc(Nat.add(f, h), m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
              Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 2), Hp.V.rc(Nat.add(f, h), m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) &&
              Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 4), Hp.V.rc(Nat.add(f, h), m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))))) == True{} : Bool}
          (%ht : {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d),
            Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
            Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) &&
            Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 4), Hp.V.rc(f, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))))) == True{} : Bool}; r),
        hf =>
          +mk = Hp.V.mask(m, c)
          +rk = {(%hf : {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d),
            Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
            Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) &&
            Hp.V.rc.kid(U32.and(mk, 4), Hp.V.rc(f, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))))) == True{} : Bool}; r) :
            {Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
              Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) &&
              Hp.V.rc.kid(U32.and(mk, 4), Hp.V.rc(f, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n)))) == True{} : Bool}}
          +r2 = view.bool.and3_1(
            Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))),
            Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))),
            Hp.V.rc.kid(U32.and(mk, 4), Hp.V.rc(f, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n)))), rk)
          +r3 = view.bool.and3_2(
            Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))),
            Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))),
            Hp.V.rc.kid(U32.and(mk, 4), Hp.V.rc(f, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n)))), rk)
          +r4 = view.bool.and3_3(
            Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))),
            Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))),
            Hp.V.rc.kid(U32.and(mk, 4), Hp.V.rc(f, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n)))), rk)
          %Equal.sym(Bool, U32.is_zero(Hp.Tg(m, c)), False{}, hf) :
            {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d),
              Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(Nat.add(f, h), m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
              Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(Nat.add(f, h), m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) &&
              Hp.V.rc.kid(U32.and(mk, 4), Hp.V.rc(Nat.add(f, h), m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))))) == True{} : Bool}
          view.bool.and3_i(
            Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(Nat.add(f, h), m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))),
            Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(Nat.add(f, h), m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))),
            Hp.V.rc.kid(U32.and(mk, 4), Hp.V.rc(Nat.add(f, h), m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n)))),
            view.rc.kid.imp(U32.and(mk, 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))),
              Hp.V.rc(Nat.add(f, h), m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))), r2,
              hz => hr => Hp.view.rc_more(f, h, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), hr)),
            view.rc.kid.imp(U32.and(mk, 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))),
              Hp.V.rc(Nat.add(f, h), m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))), r3,
              hz => hr => Hp.view.rc_more(f, h, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), hr)),
            view.rc.kid.imp(U32.and(mk, 4), Hp.V.rc(f, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))),
              Hp.V.rc(Nat.add(f, h), m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))), r4,
              hz => hr => Hp.view.rc_more(f, h, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n)), hr))))

def Hp.view.rc_up(g, m, c, d, d2, hd, r):
  match g:
    case 0n:
      K.bool.ff({Hp.V.rc(0n, m, c, d2) == True{} : Bool}, r)
    case 1n+f:
      K.bool.case(U32.is_zero(Hp.Tg(m, c)), {Hp.V.rc(1n+f, m, c, d2) == True{} : Bool},
        ht =>
          +rv = {(%ht : {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d),
            Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
            Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) &&
            Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 4), Hp.V.rc(f, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))))) == True{} : Bool}; r) :
            {U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d) == True{} : Bool}}
          %Equal.sym(Bool, U32.is_zero(Hp.Tg(m, c)), True{}, ht) :
            {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d2),
              Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d2, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
              Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d2, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) &&
              Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 4), Hp.V.rc(f, m, Hp.Fd(4n, m, c), Nat.add(d2, Hs.Tbl.bind(Hp.Tg(m, c), 4n))))) == True{} : Bool}
          K.bool.case(U32.is_zero(Hp.Fv(m, c)), {U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d2) == True{} : Bool},
            hz => K.bool.or_l(U32.is_zero(Hp.Fv(m, c)), Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d2), hz),
            hnz =>
              K.bool.or_r(U32.is_zero(Hp.Fv(m, c)), Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d2),
                view.nat.lt_le(U32.to_nat(Hp.Fd(2n, m, c)), d, d2,
                  (%hnz : {Bool.or(_, Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d)) == True{} : Bool}; rv), hd))),
        hf =>
          +mk = Hp.V.mask(m, c)
          +rk = {(%hf : {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d),
            Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
            Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) &&
            Hp.V.rc.kid(U32.and(mk, 4), Hp.V.rc(f, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))))) == True{} : Bool}; r) :
            {Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
              Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) &&
              Hp.V.rc.kid(U32.and(mk, 4), Hp.V.rc(f, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n)))) == True{} : Bool}}
          +r2 = view.bool.and3_1(
            Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))),
            Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))),
            Hp.V.rc.kid(U32.and(mk, 4), Hp.V.rc(f, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n)))), rk)
          +r3 = view.bool.and3_2(
            Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))),
            Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))),
            Hp.V.rc.kid(U32.and(mk, 4), Hp.V.rc(f, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n)))), rk)
          +r4 = view.bool.and3_3(
            Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))),
            Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))),
            Hp.V.rc.kid(U32.and(mk, 4), Hp.V.rc(f, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n)))), rk)
          %Equal.sym(Bool, U32.is_zero(Hp.Tg(m, c)), False{}, hf) :
            {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d2),
              Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d2, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
              Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d2, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) &&
              Hp.V.rc.kid(U32.and(mk, 4), Hp.V.rc(f, m, Hp.Fd(4n, m, c), Nat.add(d2, Hs.Tbl.bind(Hp.Tg(m, c), 4n))))) == True{} : Bool}
          view.bool.and3_i(
            Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d2, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))),
            Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d2, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))),
            Hp.V.rc.kid(U32.and(mk, 4), Hp.V.rc(f, m, Hp.Fd(4n, m, c), Nat.add(d2, Hs.Tbl.bind(Hp.Tg(m, c), 4n)))),
            view.rc.kid.imp(U32.and(mk, 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))),
              Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d2, Hs.Tbl.bind(Hp.Tg(m, c), 2n))), r2,
              hz => hr => Hp.view.rc_up(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)),
                Nat.add(d2, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), view.nat.le_add_r(d, d2, Hs.Tbl.bind(Hp.Tg(m, c), 2n), hd), hr)),
            view.rc.kid.imp(U32.and(mk, 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))),
              Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d2, Hs.Tbl.bind(Hp.Tg(m, c), 3n))), r3,
              hz => hr => Hp.view.rc_up(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)),
                Nat.add(d2, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), view.nat.le_add_r(d, d2, Hs.Tbl.bind(Hp.Tg(m, c), 3n), hd), hr)),
            view.rc.kid.imp(U32.and(mk, 4), Hp.V.rc(f, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))),
              Hp.V.rc(f, m, Hp.Fd(4n, m, c), Nat.add(d2, Hs.Tbl.bind(Hp.Tg(m, c), 4n))), r4,
              hz => hr => Hp.view.rc_up(f, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n)),
                Nat.add(d2, Hs.Tbl.bind(Hp.Tg(m, c), 4n)), view.nat.le_add_r(d, d2, Hs.Tbl.bind(Hp.Tg(m, c), 4n), hd), hr))))

# V.keep / V.build helpers
# ------------------------

def view.keep.ok(zero: Bool, r: Maybe<&2, Bk.Term>, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +e: {Hp.V.keep(zero, r, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) ->
  Pair({zero == False{} : Bool}, Pair({r == Some{t} : Maybe<&2, Bk.Term>}, {Hp.V.chk(x, m, c, d, t) == True{} : Bool})):
  match zero r:
    case False{} Some{+u}:
      K.bool.case(Hp.V.chk(x, m, c, d, u),
        Pair({False{} == False{} : Bool}, Pair({Some{u} == Some{t} : Maybe<&2, Bk.Term>}, {Hp.V.chk(x, m, c, d, t) == True{} : Bool})),
        ht =>
          +es = {(%ht : {Bool.pick(Maybe<&2, Bk.Term>, _, Some{u}, None{}) == Some{t} : Maybe<&2, Bk.Term>}; e) :
            {Some{u} == Some{t} : Maybe<&2, Bk.Term>}}
          +ut = view.maybe.inj(Bk.Term, u, t, es)
          Tuple{{==}, Tuple{es, (%ut : {Hp.V.chk(x, m, c, d, _) == True{} : Bool}; ht)}},
        hf =>
          view.maybe.absurd(Bk.Term,
            Pair({False{} == False{} : Bool}, Pair({Some{u} == Some{t} : Maybe<&2, Bk.Term>}, {Hp.V.chk(x, m, c, d, t) == True{} : Bool})), t,
            (%hf : {Bool.pick(Maybe<&2, Bk.Term>, _, Some{u}, None{}) == Some{t} : Maybe<&2, Bk.Term>}; e)))
    case False{} None{}:
      view.maybe.absurd(Bk.Term,
        Pair({False{} == False{} : Bool}, Pair({None{} == Some{t} : Maybe<&2, Bk.Term>}, {Hp.V.chk(x, m, c, d, t) == True{} : Bool})), t, e)
    case True{} _:
      view.maybe.absurd(Bk.Term,
        Pair({True{} == False{} : Bool}, Pair({r == Some{t} : Maybe<&2, Bk.Term>}, {Hp.V.chk(x, m, c, d, t) == True{} : Bool})), t, e)

def view.keep.zero(+zero: Bool, +r: Maybe<&2, Bk.Term>, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +e: {Hp.V.keep(zero, r, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) -> {zero == False{} : Bool}:
  Pair.fst({zero == False{} : Bool}, Pair({r == Some{t} : Maybe<&2, Bk.Term>}, {Hp.V.chk(x, m, c, d, t) == True{} : Bool}),
    view.keep.ok(zero, r, x, m, c, d, t, e))

def view.keep.build(+zero: Bool, +r: Maybe<&2, Bk.Term>, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +e: {Hp.V.keep(zero, r, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) -> {r == Some{t} : Maybe<&2, Bk.Term>}:
  Pair.fst({r == Some{t} : Maybe<&2, Bk.Term>}, {Hp.V.chk(x, m, c, d, t) == True{} : Bool},
    Pair.snd({zero == False{} : Bool}, Pair({r == Some{t} : Maybe<&2, Bk.Term>}, {Hp.V.chk(x, m, c, d, t) == True{} : Bool}),
      view.keep.ok(zero, r, x, m, c, d, t, e)))

def view.keep.chk(+zero: Bool, +r: Maybe<&2, Bk.Term>, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +e: {Hp.V.keep(zero, r, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) -> {Hp.V.chk(x, m, c, d, t) == True{} : Bool}:
  Pair.snd({r == Some{t} : Maybe<&2, Bk.Term>}, {Hp.V.chk(x, m, c, d, t) == True{} : Bool},
    Pair.snd({zero == False{} : Bool}, Pair({r == Some{t} : Maybe<&2, Bk.Term>}, {Hp.V.chk(x, m, c, d, t) == True{} : Bool}),
      view.keep.ok(zero, r, x, m, c, d, t, e)))

def view.keep.of(+zero: Bool, +r: Maybe<&2, Bk.Term>, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +hz: {zero == False{} : Bool}, +hr: {r == Some{t} : Maybe<&2, Bk.Term>}, +hc: {Hp.V.chk(x, m, c, d, t) == True{} : Bool}) ->
  {Hp.V.keep(zero, r, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}:
  %Equal.sym(Bool, zero, False{}, hz) : {Hp.V.keep(_, r, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}
  %Equal.sym(Maybe<&2, Bk.Term>, r, Some{t}, hr) : {Hp.V.keep(False{}, _, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}
  %Equal.sym(Bool, Hp.V.chk(x, m, c, d, t), True{}, hc) : {Bool.pick(Maybe<&2, Bk.Term>, _, Some{t}, None{}) == Some{t} : Maybe<&2, Bk.Term>}
  {==}

def Hp.view.chk(g, x, m, c, d, t, e):
  match g:
    case 0n:
      view.maybe.absurd(Bk.Term, {Hp.V.chk(x, m, c, d, t) == True{} : Bool}, t, e)
    case 1n+f:
      +r = Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
        e2 => Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), e2),
        e3 => Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), e3),
        e4 => Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), e4))
      Pair.snd({r == Some{t} : Maybe<&2, Bk.Term>}, {Hp.V.chk(x, m, c, d, t) == True{} : Bool},
        Pair.snd({U32.is_zero(c) == False{} : Bool},
          Pair({r == Some{t} : Maybe<&2, Bk.Term>}, {Hp.V.chk(x, m, c, d, t) == True{} : Bool}),
          view.keep.ok(U32.is_zero(c), r, x, m, c, d, t, e)))

def view.mk1.tag(k: Bk.Term -> Bk.Term, +tg: U32, r: Maybe<&2, Bk.Term>, +t: Bk.Term,
  hk: @a: Bk.Term -> {Hp.V.tag(k(a)) == tg : U32}, +e: {Hp.V.mk1(k, r) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {tg == Hp.V.tag(t) : U32}:
  match r:
    case Some{+a}:
      %view.maybe.inj(Bk.Term, k(a), t, e) : {tg == Hp.V.tag(_) : U32}
      Equal.sym(U32, Hp.V.tag(k(a)), tg, hk(a))
    case None{}:
      view.maybe.absurd(Bk.Term, {tg == Hp.V.tag(t) : U32}, t, e)

def view.mk2.tag(k: Bk.Term -> Bk.Term -> Bk.Term, +tg: U32, r: Maybe<&2, Bk.Term>, s: Maybe<&2, Bk.Term>, +t: Bk.Term,
  hk: @a: Bk.Term -> @b: Bk.Term -> {Hp.V.tag(k(a, b)) == tg : U32}, +e: {Hp.V.mk2(k, r, s) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {tg == Hp.V.tag(t) : U32}:
  match r s:
    case Some{+a} Some{+b}:
      %view.maybe.inj(Bk.Term, k(a, b), t, e) : {tg == Hp.V.tag(_) : U32}
      Equal.sym(U32, Hp.V.tag(k(a, b)), tg, hk(a, b))
    case Some{_} None{}:
      view.maybe.absurd(Bk.Term, {tg == Hp.V.tag(t) : U32}, t, e)
    case None{} _:
      view.maybe.absurd(Bk.Term, {tg == Hp.V.tag(t) : U32}, t, e)

def view.mk3.tag(k: Bk.Term -> Bk.Term -> Bk.Term -> Bk.Term, +tg: U32, r: Maybe<&2, Bk.Term>, s: Maybe<&2, Bk.Term>,
  u: Maybe<&2, Bk.Term>, +t: Bk.Term,
  hk: @a: Bk.Term -> @b: Bk.Term -> @c: Bk.Term -> {Hp.V.tag(k(a, b, c)) == tg : U32},
  +e: {Hp.V.mk3(k, r, s, u) == Some{t} : Maybe<&2, Bk.Term>}) -> {tg == Hp.V.tag(t) : U32}:
  match r s u:
    case Some{+a} Some{+b} Some{+c}:
      %view.maybe.inj(Bk.Term, k(a, b, c), t, e) : {tg == Hp.V.tag(_) : U32}
      Equal.sym(U32, Hp.V.tag(k(a, b, c)), tg, hk(a, b, c))
    case Some{_} Some{_} None{}:
      view.maybe.absurd(Bk.Term, {tg == Hp.V.tag(t) : U32}, t, e)
    case Some{_} None{} _:
      view.maybe.absurd(Bk.Term, {tg == Hp.V.tag(t) : U32}, t, e)
    case None{} _ _:
      view.maybe.absurd(Bk.Term, {tg == Hp.V.tag(t) : U32}, t, e)

def view.ref.elim(inside: Bool, r: Maybe<&2, Bk.Term>, +t: Bk.Term, -G: Type,
  +e: {Hp.V.ref(inside, r) == Some{t} : Maybe<&2, Bk.Term>},
  k: @+nm: List<&2, Word(8n)> -> @+et: {Bk.Term.Ref{nm} == t : Bk.Term} -> G) -> G:
  match inside r:
    case True{} Some{Bk.Term.Ref{+nm}}:
      k(nm, view.maybe.inj(Bk.Term, Bk.Term.Ref{nm}, t, e))
    case True{} Some{Bk.Term.Var{_}}:
      view.maybe.absurd(Bk.Term, G, t, e)
    case True{} Some{Bk.Term.Ann{_, _}}:
      view.maybe.absurd(Bk.Term, G, t, e)
    case True{} Some{Bk.Term.Let{_, _, _}}:
      view.maybe.absurd(Bk.Term, G, t, e)
    case True{} Some{Bk.Term.Typ{_}}:
      view.maybe.absurd(Bk.Term, G, t, e)
    case True{} Some{Bk.Term.Min{_, _}}:
      view.maybe.absurd(Bk.Term, G, t, e)
    case True{} Some{Bk.Term.All{_, _, _}}:
      view.maybe.absurd(Bk.Term, G, t, e)
    case True{} Some{Bk.Term.Lam{_, _}}:
      view.maybe.absurd(Bk.Term, G, t, e)
    case True{} Some{Bk.Term.App{_, _, _}}:
      view.maybe.absurd(Bk.Term, G, t, e)
    case True{} Some{Bk.Term.Sig{_, _, _}}:
      view.maybe.absurd(Bk.Term, G, t, e)
    case True{} Some{Bk.Term.Tup{_, _, _}}:
      view.maybe.absurd(Bk.Term, G, t, e)
    case True{} Some{Bk.Term.Prj{_}}:
      view.maybe.absurd(Bk.Term, G, t, e)
    case True{} Some{Bk.Term.Enu{_}}:
      view.maybe.absurd(Bk.Term, G, t, e)
    case True{} Some{Bk.Term.Lab{_}}:
      view.maybe.absurd(Bk.Term, G, t, e)
    case True{} Some{Bk.Term.Mat{_, _, _}}:
      view.maybe.absurd(Bk.Term, G, t, e)
    case True{} Some{Bk.Term.Efq{}}:
      view.maybe.absurd(Bk.Term, G, t, e)
    case True{} Some{Bk.Term.Eql{_, _, _}}:
      view.maybe.absurd(Bk.Term, G, t, e)
    case True{} Some{Bk.Term.Rfl{}}:
      view.maybe.absurd(Bk.Term, G, t, e)
    case True{} Some{Bk.Term.Rwt{_, _, _}}:
      view.maybe.absurd(Bk.Term, G, t, e)
    case True{} None{}:
      view.maybe.absurd(Bk.Term, G, t, e)
    case False{} _:
      view.maybe.absurd(Bk.Term, G, t, e)

def view.enu.elim(inside: Bool, r: Maybe<&2, Bk.Term>, +t: Bk.Term, -G: Type,
  +e: {Hp.V.enu(inside, r) == Some{t} : Maybe<&2, Bk.Term>},
  k: @+ks: List<&2, List<&2, Word(8n)>> -> @+et: {Bk.Term.Enu{ks} == t : Bk.Term} -> G) -> G:
  match inside r:
    case True{} Some{Bk.Term.Enu{+ks}}:
      k(ks, view.maybe.inj(Bk.Term, Bk.Term.Enu{ks}, t, e))
    case True{} Some{Bk.Term.Var{_}}:
      view.maybe.absurd(Bk.Term, G, t, e)
    case True{} Some{Bk.Term.Ref{_}}:
      view.maybe.absurd(Bk.Term, G, t, e)
    case True{} Some{Bk.Term.Ann{_, _}}:
      view.maybe.absurd(Bk.Term, G, t, e)
    case True{} Some{Bk.Term.Let{_, _, _}}:
      view.maybe.absurd(Bk.Term, G, t, e)
    case True{} Some{Bk.Term.Typ{_}}:
      view.maybe.absurd(Bk.Term, G, t, e)
    case True{} Some{Bk.Term.Min{_, _}}:
      view.maybe.absurd(Bk.Term, G, t, e)
    case True{} Some{Bk.Term.All{_, _, _}}:
      view.maybe.absurd(Bk.Term, G, t, e)
    case True{} Some{Bk.Term.Lam{_, _}}:
      view.maybe.absurd(Bk.Term, G, t, e)
    case True{} Some{Bk.Term.App{_, _, _}}:
      view.maybe.absurd(Bk.Term, G, t, e)
    case True{} Some{Bk.Term.Sig{_, _, _}}:
      view.maybe.absurd(Bk.Term, G, t, e)
    case True{} Some{Bk.Term.Tup{_, _, _}}:
      view.maybe.absurd(Bk.Term, G, t, e)
    case True{} Some{Bk.Term.Prj{_}}:
      view.maybe.absurd(Bk.Term, G, t, e)
    case True{} Some{Bk.Term.Lab{_}}:
      view.maybe.absurd(Bk.Term, G, t, e)
    case True{} Some{Bk.Term.Mat{_, _, _}}:
      view.maybe.absurd(Bk.Term, G, t, e)
    case True{} Some{Bk.Term.Efq{}}:
      view.maybe.absurd(Bk.Term, G, t, e)
    case True{} Some{Bk.Term.Eql{_, _, _}}:
      view.maybe.absurd(Bk.Term, G, t, e)
    case True{} Some{Bk.Term.Rfl{}}:
      view.maybe.absurd(Bk.Term, G, t, e)
    case True{} Some{Bk.Term.Rwt{_, _, _}}:
      view.maybe.absurd(Bk.Term, G, t, e)
    case True{} None{}:
      view.maybe.absurd(Bk.Term, G, t, e)
    case False{} _:
      view.maybe.absurd(Bk.Term, G, t, e)

def view.ref.tag(+inside: Bool, +r: Maybe<&2, Bk.Term>, +t: Bk.Term, +e: {Hp.V.ref(inside, r) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {1 == Hp.V.tag(t) : U32}:
  view.ref.elim(inside, r, t, {1 == Hp.V.tag(t) : U32}, e, nm => et => (%et : {1 == Hp.V.tag(_) : U32}; {==}))

def view.enu.tag(+inside: Bool, +r: Maybe<&2, Bk.Term>, +t: Bk.Term, +e: {Hp.V.enu(inside, r) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {12 == Hp.V.tag(t) : U32}:
  view.enu.elim(inside, r, t, {12 == Hp.V.tag(t) : U32}, e, ks => et => (%et : {12 == Hp.V.tag(_) : U32}; {==}))

def view.lab.tag(n: Maybe<&2, List<&2, Word(8n)>>, +t: Bk.Term, +e: {Hp.V.lab(n) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {13 == Hp.V.tag(t) : U32}:
  match n:
    case Some{+k}:
      %view.maybe.inj(Bk.Term, Bk.Term.Lab{k}, t, e) : {13 == Hp.V.tag(_) : U32}
      {==}
    case None{}:
      view.maybe.absurd(Bk.Term, {13 == Hp.V.tag(t) : U32}, t, e)

def view.mat.tag(n: Maybe<&2, List<&2, Word(8n)>>, r: Maybe<&2, Bk.Term>, s: Maybe<&2, Bk.Term>, +t: Bk.Term,
  +e: {Hp.V.mat(n, r, s) == Some{t} : Maybe<&2, Bk.Term>}) -> {14 == Hp.V.tag(t) : U32}:
  match n r s:
    case Some{+k} Some{+h} Some{+m}:
      %view.maybe.inj(Bk.Term, Bk.Term.Mat{k, h, m}, t, e) : {14 == Hp.V.tag(_) : U32}
      {==}
    case Some{_} Some{_} None{}:
      view.maybe.absurd(Bk.Term, {14 == Hp.V.tag(t) : U32}, t, e)
    case Some{_} None{} _:
      view.maybe.absurd(Bk.Term, {14 == Hp.V.tag(t) : U32}, t, e)
    case None{} _ _:
      view.maybe.absurd(Bk.Term, {14 == Hp.V.tag(t) : U32}, t, e)

def view.build.tag(tag: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +q: Bk.Quan,
  r2: Nat -> Maybe<&2, Bk.Term>, r3: Nat -> Maybe<&2, Bk.Term>, r4: Nat -> Maybe<&2, Bk.Term>, +t: Bk.Term,
  +et: {U32.to_nat(Hp.Tg(m, c)) == tag : Nat}, +e: {Hp.V.build(tag, x, m, c, d, q, r2, r3, r4) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.Tg(m, c) == Hp.V.tag(t) : U32}:
  match tag:
    case 0n:
      %Equal.sym(U32, Hp.Tg(m, c), 0, view.u32.to_nat_inj(Hp.Tg(m, c), 0, et)) : {_ == Hp.V.tag(t) : U32}
      +v = {Bk.Term.Var{Bool.pick(Nat, U32.is_zero(Hp.Fv(m, c)), d, U32.to_nat(Hp.Fd(2n, m, c)))} : Bk.Term}
      %view.maybe.inj(Bk.Term, v, t, e) : {0 == Hp.V.tag(_) : U32}
      {==}
    case 1n:
      %Equal.sym(U32, Hp.Tg(m, c), 1, view.u32.to_nat_inj(Hp.Tg(m, c), 1, et)) : {_ == Hp.V.tag(t) : U32}
      view.ref.tag(U32.is_le(c, Hp.Cx.im(x)), Hp.V.img.at(Hp.Cx.img(x), c), t, e)
    case 2n:
      %Equal.sym(U32, Hp.Tg(m, c), 2, view.u32.to_nat_inj(Hp.Tg(m, c), 2, et)) : {_ == Hp.V.tag(t) : U32}
      view.mk2.tag(a => b => Bk.Term.Ann{a, b}, 2, r2(d), r3(d), t, a => b => {==}, e)
    case 3n:
      %Equal.sym(U32, Hp.Tg(m, c), 3, view.u32.to_nat_inj(Hp.Tg(m, c), 3, et)) : {_ == Hp.V.tag(t) : U32}
      view.mk2.tag(a => b => Bk.Term.Let{q, a, b}, 3, r2(d), r3(1n+d), t, a => b => {==}, e)
    case 4n:
      %Equal.sym(U32, Hp.Tg(m, c), 4, view.u32.to_nat_inj(Hp.Tg(m, c), 4, et)) : {_ == Hp.V.tag(t) : U32}
      view.mk1.tag(a => Bk.Term.Typ{a}, 4, r2(d), t, a => {==}, e)
    case 5n:
      %Equal.sym(U32, Hp.Tg(m, c), 5, view.u32.to_nat_inj(Hp.Tg(m, c), 5, et)) : {_ == Hp.V.tag(t) : U32}
      view.mk2.tag(a => b => Bk.Term.Min{a, b}, 5, r2(d), r3(d), t, a => b => {==}, e)
    case 6n:
      %Equal.sym(U32, Hp.Tg(m, c), 6, view.u32.to_nat_inj(Hp.Tg(m, c), 6, et)) : {_ == Hp.V.tag(t) : U32}
      view.mk2.tag(a => b => Bk.Term.All{q, a, b}, 6, r2(d), r3(1n+d), t, a => b => {==}, e)
    case 7n:
      %Equal.sym(U32, Hp.Tg(m, c), 7, view.u32.to_nat_inj(Hp.Tg(m, c), 7, et)) : {_ == Hp.V.tag(t) : U32}
      view.mk1.tag(a => Bk.Term.Lam{q, a}, 7, r2(1n+d), t, a => {==}, e)
    case 8n:
      %Equal.sym(U32, Hp.Tg(m, c), 8, view.u32.to_nat_inj(Hp.Tg(m, c), 8, et)) : {_ == Hp.V.tag(t) : U32}
      view.mk2.tag(a => b => Bk.Term.App{q, a, b}, 8, r2(d), r3(d), t, a => b => {==}, e)
    case 9n:
      %Equal.sym(U32, Hp.Tg(m, c), 9, view.u32.to_nat_inj(Hp.Tg(m, c), 9, et)) : {_ == Hp.V.tag(t) : U32}
      view.mk2.tag(a => b => Bk.Term.Sig{q, a, b}, 9, r2(d), r3(1n+d), t, a => b => {==}, e)
    case 10n:
      %Equal.sym(U32, Hp.Tg(m, c), 10, view.u32.to_nat_inj(Hp.Tg(m, c), 10, et)) : {_ == Hp.V.tag(t) : U32}
      view.mk2.tag(a => b => Bk.Term.Tup{q, a, b}, 10, r2(d), r3(d), t, a => b => {==}, e)
    case 11n:
      %Equal.sym(U32, Hp.Tg(m, c), 11, view.u32.to_nat_inj(Hp.Tg(m, c), 11, et)) : {_ == Hp.V.tag(t) : U32}
      view.mk1.tag(a => Bk.Term.Prj{a}, 11, r2(d), t, a => {==}, e)
    case 12n:
      %Equal.sym(U32, Hp.Tg(m, c), 12, view.u32.to_nat_inj(Hp.Tg(m, c), 12, et)) : {_ == Hp.V.tag(t) : U32}
      view.enu.tag(U32.is_le(c, Hp.Cx.im(x)), Hp.V.img.at(Hp.Cx.img(x), c), t, e)
    case 13n:
      %Equal.sym(U32, Hp.Tg(m, c), 13, view.u32.to_nat_inj(Hp.Tg(m, c), 13, et)) : {_ == Hp.V.tag(t) : U32}
      view.lab.tag(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), t, e)
    case 14n:
      %Equal.sym(U32, Hp.Tg(m, c), 14, view.u32.to_nat_inj(Hp.Tg(m, c), 14, et)) : {_ == Hp.V.tag(t) : U32}
      view.mat.tag(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), r3(d), r4(d), t, e)
    case 15n:
      %Equal.sym(U32, Hp.Tg(m, c), 15, view.u32.to_nat_inj(Hp.Tg(m, c), 15, et)) : {_ == Hp.V.tag(t) : U32}
      %view.maybe.inj(Bk.Term, Bk.Term.Efq{}, t, e) : {15 == Hp.V.tag(_) : U32}
      {==}
    case 16n:
      %Equal.sym(U32, Hp.Tg(m, c), 16, view.u32.to_nat_inj(Hp.Tg(m, c), 16, et)) : {_ == Hp.V.tag(t) : U32}
      view.mk3.tag(a => b => u => Bk.Term.Eql{a, b, u}, 16, r2(d), r3(d), r4(d), t, a => b => u => {==}, e)
    case 17n:
      %Equal.sym(U32, Hp.Tg(m, c), 17, view.u32.to_nat_inj(Hp.Tg(m, c), 17, et)) : {_ == Hp.V.tag(t) : U32}
      %view.maybe.inj(Bk.Term, Bk.Term.Rfl{}, t, e) : {17 == Hp.V.tag(_) : U32}
      {==}
    case 18n:
      %Equal.sym(U32, Hp.Tg(m, c), 18, view.u32.to_nat_inj(Hp.Tg(m, c), 18, et)) : {_ == Hp.V.tag(t) : U32}
      view.mk3.tag(a => b => u => Bk.Term.Rwt{a, b, u}, 18, r2(d), r3(2n+d), r4(d), t, a => b => u => {==}, e)
    case 19n+p:
      view.maybe.absurd(Bk.Term, {Hp.Tg(m, c) == Hp.V.tag(t) : U32}, t, e)

def Hp.view.tag(g, x, m, c, d, t, e):
  match g:
    case 0n:
      view.maybe.absurd(Bk.Term, {Hp.Tg(m, c) == Hp.V.tag(t) : U32}, t, e)
    case 1n+f:
      +rb = Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
        e2 => Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), e2),
        e3 => Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), e3),
        e4 => Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), e4))
      +eb = Pair.fst({rb == Some{t} : Maybe<&2, Bk.Term>}, {Hp.V.chk(x, m, c, d, t) == True{} : Bool},
        Pair.snd({U32.is_zero(c) == False{} : Bool},
          Pair({rb == Some{t} : Maybe<&2, Bk.Term>}, {Hp.V.chk(x, m, c, d, t) == True{} : Bool}),
          view.keep.ok(U32.is_zero(c), rb, x, m, c, d, t, e)))
      view.build.tag(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
        e2 => Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), e2),
        e3 => Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), e3),
        e4 => Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), e4), t, {==}, eb)

# view.kid helpers and law
# ------------------------

def view.mk1.kid2(k: Bk.Term -> Bk.Term, r: Maybe<&2, Bk.Term>, +t: Bk.Term,
  hk: @a: Bk.Term -> {Hp.V.kid(k(a), 2n) == Some{a} : Maybe<&2, Bk.Term>},
  +e: {Hp.V.mk1(k, r) == Some{t} : Maybe<&2, Bk.Term>}) -> {r == Hp.V.kid(t, 2n) : Maybe<&2, Bk.Term>}:
  match r:
    case Some{+a}:
      %view.maybe.inj(Bk.Term, k(a), t, e) : {Some{a} == Hp.V.kid(_, 2n) : Maybe<&2, Bk.Term>}
      Equal.sym(Maybe<&2, Bk.Term>, Hp.V.kid(k(a), 2n), Some{a}, hk(a))
    case None{}:
      view.maybe.absurd(Bk.Term, {None{} == Hp.V.kid(t, 2n) : Maybe<&2, Bk.Term>}, t, e)

def view.mk2.kid2(k: Bk.Term -> Bk.Term -> Bk.Term, r: Maybe<&2, Bk.Term>, s: Maybe<&2, Bk.Term>, +t: Bk.Term,
  hk: @a: Bk.Term -> @b: Bk.Term -> {Hp.V.kid(k(a, b), 2n) == Some{a} : Maybe<&2, Bk.Term>},
  +e: {Hp.V.mk2(k, r, s) == Some{t} : Maybe<&2, Bk.Term>}) -> {r == Hp.V.kid(t, 2n) : Maybe<&2, Bk.Term>}:
  match r s:
    case Some{+a} Some{+b}:
      %view.maybe.inj(Bk.Term, k(a, b), t, e) : {Some{a} == Hp.V.kid(_, 2n) : Maybe<&2, Bk.Term>}
      Equal.sym(Maybe<&2, Bk.Term>, Hp.V.kid(k(a, b), 2n), Some{a}, hk(a, b))
    case Some{_} None{}:
      view.maybe.absurd(Bk.Term, {r == Hp.V.kid(t, 2n) : Maybe<&2, Bk.Term>}, t, e)
    case None{} _:
      view.maybe.absurd(Bk.Term, {r == Hp.V.kid(t, 2n) : Maybe<&2, Bk.Term>}, t, e)

def view.mk2.kid3(k: Bk.Term -> Bk.Term -> Bk.Term, r: Maybe<&2, Bk.Term>, s: Maybe<&2, Bk.Term>, +t: Bk.Term,
  hk: @a: Bk.Term -> @b: Bk.Term -> {Hp.V.kid(k(a, b), 3n) == Some{b} : Maybe<&2, Bk.Term>},
  +e: {Hp.V.mk2(k, r, s) == Some{t} : Maybe<&2, Bk.Term>}) -> {s == Hp.V.kid(t, 3n) : Maybe<&2, Bk.Term>}:
  match r s:
    case Some{+a} Some{+b}:
      %view.maybe.inj(Bk.Term, k(a, b), t, e) : {Some{b} == Hp.V.kid(_, 3n) : Maybe<&2, Bk.Term>}
      Equal.sym(Maybe<&2, Bk.Term>, Hp.V.kid(k(a, b), 3n), Some{b}, hk(a, b))
    case Some{_} None{}:
      view.maybe.absurd(Bk.Term, {s == Hp.V.kid(t, 3n) : Maybe<&2, Bk.Term>}, t, e)
    case None{} _:
      view.maybe.absurd(Bk.Term, {s == Hp.V.kid(t, 3n) : Maybe<&2, Bk.Term>}, t, e)

def view.mat.kid3(n: Maybe<&2, List<&2, Word(8n)>>, r: Maybe<&2, Bk.Term>, s: Maybe<&2, Bk.Term>, +t: Bk.Term,
  +e: {Hp.V.mat(n, r, s) == Some{t} : Maybe<&2, Bk.Term>}) -> {r == Hp.V.kid(t, 3n) : Maybe<&2, Bk.Term>}:
  match n r s:
    case Some{+k} Some{+h} Some{+m}:
      %view.maybe.inj(Bk.Term, Bk.Term.Mat{k, h, m}, t, e) :
        {Some{h} == Hp.V.kid(_, 3n) : Maybe<&2, Bk.Term>}
      {==}
    case Some{_} Some{_} None{}:
      view.maybe.absurd(Bk.Term, {r == Hp.V.kid(t, 3n) : Maybe<&2, Bk.Term>}, t, e)
    case Some{_} None{} _:
      view.maybe.absurd(Bk.Term, {r == Hp.V.kid(t, 3n) : Maybe<&2, Bk.Term>}, t, e)
    case None{} _ _:
      view.maybe.absurd(Bk.Term, {r == Hp.V.kid(t, 3n) : Maybe<&2, Bk.Term>}, t, e)

def view.mat.kid4(n: Maybe<&2, List<&2, Word(8n)>>, r: Maybe<&2, Bk.Term>, s: Maybe<&2, Bk.Term>, +t: Bk.Term,
  +e: {Hp.V.mat(n, r, s) == Some{t} : Maybe<&2, Bk.Term>}) -> {s == Hp.V.kid(t, 4n) : Maybe<&2, Bk.Term>}:
  match n r s:
    case Some{+k} Some{+h} Some{+m}:
      %view.maybe.inj(Bk.Term, Bk.Term.Mat{k, h, m}, t, e) :
        {Some{m} == Hp.V.kid(_, 4n) : Maybe<&2, Bk.Term>}
      {==}
    case Some{_} Some{_} None{}:
      view.maybe.absurd(Bk.Term, {s == Hp.V.kid(t, 4n) : Maybe<&2, Bk.Term>}, t, e)
    case Some{_} None{} _:
      view.maybe.absurd(Bk.Term, {s == Hp.V.kid(t, 4n) : Maybe<&2, Bk.Term>}, t, e)
    case None{} _ _:
      view.maybe.absurd(Bk.Term, {s == Hp.V.kid(t, 4n) : Maybe<&2, Bk.Term>}, t, e)

def view.mk3.kid2(k: Bk.Term -> Bk.Term -> Bk.Term -> Bk.Term, r: Maybe<&2, Bk.Term>, s: Maybe<&2, Bk.Term>,
  u: Maybe<&2, Bk.Term>, +t: Bk.Term,
  hk: @a: Bk.Term -> @b: Bk.Term -> @c: Bk.Term -> {Hp.V.kid(k(a, b, c), 2n) == Some{a} : Maybe<&2, Bk.Term>},
  +e: {Hp.V.mk3(k, r, s, u) == Some{t} : Maybe<&2, Bk.Term>}) -> {r == Hp.V.kid(t, 2n) : Maybe<&2, Bk.Term>}:
  match r s u:
    case Some{+a} Some{+b} Some{+c}:
      %view.maybe.inj(Bk.Term, k(a, b, c), t, e) : {Some{a} == Hp.V.kid(_, 2n) : Maybe<&2, Bk.Term>}
      Equal.sym(Maybe<&2, Bk.Term>, Hp.V.kid(k(a, b, c), 2n), Some{a}, hk(a, b, c))
    case Some{_} Some{_} None{}:
      view.maybe.absurd(Bk.Term, {r == Hp.V.kid(t, 2n) : Maybe<&2, Bk.Term>}, t, e)
    case Some{_} None{} _:
      view.maybe.absurd(Bk.Term, {r == Hp.V.kid(t, 2n) : Maybe<&2, Bk.Term>}, t, e)
    case None{} _ _:
      view.maybe.absurd(Bk.Term, {r == Hp.V.kid(t, 2n) : Maybe<&2, Bk.Term>}, t, e)

def view.mk3.kid3(k: Bk.Term -> Bk.Term -> Bk.Term -> Bk.Term, r: Maybe<&2, Bk.Term>, s: Maybe<&2, Bk.Term>,
  u: Maybe<&2, Bk.Term>, +t: Bk.Term,
  hk: @a: Bk.Term -> @b: Bk.Term -> @c: Bk.Term -> {Hp.V.kid(k(a, b, c), 3n) == Some{b} : Maybe<&2, Bk.Term>},
  +e: {Hp.V.mk3(k, r, s, u) == Some{t} : Maybe<&2, Bk.Term>}) -> {s == Hp.V.kid(t, 3n) : Maybe<&2, Bk.Term>}:
  match r s u:
    case Some{+a} Some{+b} Some{+c}:
      %view.maybe.inj(Bk.Term, k(a, b, c), t, e) : {Some{b} == Hp.V.kid(_, 3n) : Maybe<&2, Bk.Term>}
      Equal.sym(Maybe<&2, Bk.Term>, Hp.V.kid(k(a, b, c), 3n), Some{b}, hk(a, b, c))
    case Some{_} Some{_} None{}:
      view.maybe.absurd(Bk.Term, {s == Hp.V.kid(t, 3n) : Maybe<&2, Bk.Term>}, t, e)
    case Some{_} None{} _:
      view.maybe.absurd(Bk.Term, {s == Hp.V.kid(t, 3n) : Maybe<&2, Bk.Term>}, t, e)
    case None{} _ _:
      view.maybe.absurd(Bk.Term, {s == Hp.V.kid(t, 3n) : Maybe<&2, Bk.Term>}, t, e)

def view.mk3.kid4(k: Bk.Term -> Bk.Term -> Bk.Term -> Bk.Term, r: Maybe<&2, Bk.Term>, s: Maybe<&2, Bk.Term>,
  u: Maybe<&2, Bk.Term>, +t: Bk.Term,
  hk: @a: Bk.Term -> @b: Bk.Term -> @c: Bk.Term -> {Hp.V.kid(k(a, b, c), 4n) == Some{c} : Maybe<&2, Bk.Term>},
  +e: {Hp.V.mk3(k, r, s, u) == Some{t} : Maybe<&2, Bk.Term>}) -> {u == Hp.V.kid(t, 4n) : Maybe<&2, Bk.Term>}:
  match r s u:
    case Some{+a} Some{+b} Some{+c}:
      %view.maybe.inj(Bk.Term, k(a, b, c), t, e) : {Some{c} == Hp.V.kid(_, 4n) : Maybe<&2, Bk.Term>}
      Equal.sym(Maybe<&2, Bk.Term>, Hp.V.kid(k(a, b, c), 4n), Some{c}, hk(a, b, c))
    case Some{_} Some{_} None{}:
      view.maybe.absurd(Bk.Term, {u == Hp.V.kid(t, 4n) : Maybe<&2, Bk.Term>}, t, e)
    case Some{_} None{} _:
      view.maybe.absurd(Bk.Term, {u == Hp.V.kid(t, 4n) : Maybe<&2, Bk.Term>}, t, e)
    case None{} _ _:
      view.maybe.absurd(Bk.Term, {u == Hp.V.kid(t, 4n) : Maybe<&2, Bk.Term>}, t, e)

def view.kid.zero(-G: Type, +tg: U32, +hk: {U32.is_zero(U32.and(Hs.Tbl.mask(tg), 0)) == False{} : Bool}) -> G:
  +hz = Equal.cong(U32, Bool, z => U32.is_zero(z), U32.and(Hs.Tbl.mask(tg), 0), 0, Hs.mask.and_zero(Hs.Tbl.mask(tg)))
  K.bool.tf2(G, U32.is_zero(U32.and(Hs.Tbl.mask(tg), 0)), hz, hk)

def view.kid.k2(tag: Nat, +g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +q: Bk.Quan, +t: Bk.Term,
  +et: {U32.to_nat(Hp.Tg(m, c)) == tag : Nat},
  +eb: {Hp.V.build(tag, x, m, c, d, q, e2 => Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), e2),
    e3 => Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), e3), e4 => Hp.V.tm(g, x, m, Hp.Fd(4n, m, c), e4)) == Some{t} : Maybe<&2, Bk.Term>},
  +hk: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 1)) == False{} : Bool}) ->
  {Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) == Hp.V.kid(t, 2n) : Maybe<&2, Bk.Term>}:
  match tag:
    case 0n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 0, et)
      K.bool.tf({Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) == Hp.V.kid(t, 2n) : Maybe<&2, Bk.Term>},
        (%eg : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; hk))
    case 1n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 1, et)
      K.bool.tf({Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) == Hp.V.kid(t, 2n) : Maybe<&2, Bk.Term>},
        (%eg : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; hk))
    case 2n:
      %Equal.sym(U32, Hp.Tg(m, c), 2, view.u32.to_nat_inj(Hp.Tg(m, c), 2, et)) :
        {Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(_, 2n))) == Hp.V.kid(t, 2n) : Maybe<&2, Bk.Term>}
      %Equal.sym(Nat, Nat.add(d, 0n), d, view.nat.add_0(d)) : {Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), _) == Hp.V.kid(t, 2n) : Maybe<&2, Bk.Term>}
      view.mk2.kid2(a => b => Bk.Term.Ann{a, b}, Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), d), t, a => b => {==}, eb)
    case 3n:
      %Equal.sym(U32, Hp.Tg(m, c), 3, view.u32.to_nat_inj(Hp.Tg(m, c), 3, et)) :
        {Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(_, 2n))) == Hp.V.kid(t, 2n) : Maybe<&2, Bk.Term>}
      %Equal.sym(Nat, Nat.add(d, 0n), d, view.nat.add_0(d)) : {Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), _) == Hp.V.kid(t, 2n) : Maybe<&2, Bk.Term>}
      view.mk2.kid2(a => b => Bk.Term.Let{q, a, b}, Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), 1n+d), t, a => b => {==}, eb)
    case 4n:
      %Equal.sym(U32, Hp.Tg(m, c), 4, view.u32.to_nat_inj(Hp.Tg(m, c), 4, et)) :
        {Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(_, 2n))) == Hp.V.kid(t, 2n) : Maybe<&2, Bk.Term>}
      %Equal.sym(Nat, Nat.add(d, 0n), d, view.nat.add_0(d)) : {Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), _) == Hp.V.kid(t, 2n) : Maybe<&2, Bk.Term>}
      view.mk1.kid2(a => Bk.Term.Typ{a}, Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), d), t, a => {==}, eb)
    case 5n:
      %Equal.sym(U32, Hp.Tg(m, c), 5, view.u32.to_nat_inj(Hp.Tg(m, c), 5, et)) :
        {Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(_, 2n))) == Hp.V.kid(t, 2n) : Maybe<&2, Bk.Term>}
      %Equal.sym(Nat, Nat.add(d, 0n), d, view.nat.add_0(d)) : {Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), _) == Hp.V.kid(t, 2n) : Maybe<&2, Bk.Term>}
      view.mk2.kid2(a => b => Bk.Term.Min{a, b}, Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), d), t, a => b => {==}, eb)
    case 6n:
      %Equal.sym(U32, Hp.Tg(m, c), 6, view.u32.to_nat_inj(Hp.Tg(m, c), 6, et)) :
        {Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(_, 2n))) == Hp.V.kid(t, 2n) : Maybe<&2, Bk.Term>}
      %Equal.sym(Nat, Nat.add(d, 0n), d, view.nat.add_0(d)) : {Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), _) == Hp.V.kid(t, 2n) : Maybe<&2, Bk.Term>}
      view.mk2.kid2(a => b => Bk.Term.All{q, a, b}, Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), 1n+d), t, a => b => {==}, eb)
    case 7n:
      %Equal.sym(U32, Hp.Tg(m, c), 7, view.u32.to_nat_inj(Hp.Tg(m, c), 7, et)) :
        {Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(_, 2n))) == Hp.V.kid(t, 2n) : Maybe<&2, Bk.Term>}
      %Equal.sym(Nat, Nat.add(d, 1n), 1n+d, view.nat.add_1(d)) : {Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), _) == Hp.V.kid(t, 2n) : Maybe<&2, Bk.Term>}
      view.mk1.kid2(a => Bk.Term.Lam{q, a}, Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), 1n+d), t, a => {==}, eb)
    case 8n:
      %Equal.sym(U32, Hp.Tg(m, c), 8, view.u32.to_nat_inj(Hp.Tg(m, c), 8, et)) :
        {Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(_, 2n))) == Hp.V.kid(t, 2n) : Maybe<&2, Bk.Term>}
      %Equal.sym(Nat, Nat.add(d, 0n), d, view.nat.add_0(d)) : {Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), _) == Hp.V.kid(t, 2n) : Maybe<&2, Bk.Term>}
      view.mk2.kid2(a => b => Bk.Term.App{q, a, b}, Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), d), t, a => b => {==}, eb)
    case 9n:
      %Equal.sym(U32, Hp.Tg(m, c), 9, view.u32.to_nat_inj(Hp.Tg(m, c), 9, et)) :
        {Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(_, 2n))) == Hp.V.kid(t, 2n) : Maybe<&2, Bk.Term>}
      %Equal.sym(Nat, Nat.add(d, 0n), d, view.nat.add_0(d)) : {Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), _) == Hp.V.kid(t, 2n) : Maybe<&2, Bk.Term>}
      view.mk2.kid2(a => b => Bk.Term.Sig{q, a, b}, Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), 1n+d), t, a => b => {==}, eb)
    case 10n:
      %Equal.sym(U32, Hp.Tg(m, c), 10, view.u32.to_nat_inj(Hp.Tg(m, c), 10, et)) :
        {Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(_, 2n))) == Hp.V.kid(t, 2n) : Maybe<&2, Bk.Term>}
      %Equal.sym(Nat, Nat.add(d, 0n), d, view.nat.add_0(d)) : {Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), _) == Hp.V.kid(t, 2n) : Maybe<&2, Bk.Term>}
      view.mk2.kid2(a => b => Bk.Term.Tup{q, a, b}, Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), d), t, a => b => {==}, eb)
    case 11n:
      %Equal.sym(U32, Hp.Tg(m, c), 11, view.u32.to_nat_inj(Hp.Tg(m, c), 11, et)) :
        {Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(_, 2n))) == Hp.V.kid(t, 2n) : Maybe<&2, Bk.Term>}
      %Equal.sym(Nat, Nat.add(d, 0n), d, view.nat.add_0(d)) : {Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), _) == Hp.V.kid(t, 2n) : Maybe<&2, Bk.Term>}
      view.mk1.kid2(a => Bk.Term.Prj{a}, Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), d), t, a => {==}, eb)
    case 12n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 12, et)
      K.bool.tf({Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) == Hp.V.kid(t, 2n) : Maybe<&2, Bk.Term>},
        (%eg : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; hk))
    case 13n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 13, et)
      K.bool.tf({Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) == Hp.V.kid(t, 2n) : Maybe<&2, Bk.Term>},
        (%eg : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; hk))
    case 14n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 14, et)
      K.bool.tf({Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) == Hp.V.kid(t, 2n) : Maybe<&2, Bk.Term>},
        (%eg : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; hk))
    case 15n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 15, et)
      K.bool.tf({Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) == Hp.V.kid(t, 2n) : Maybe<&2, Bk.Term>},
        (%eg : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; hk))
    case 16n:
      %Equal.sym(U32, Hp.Tg(m, c), 16, view.u32.to_nat_inj(Hp.Tg(m, c), 16, et)) :
        {Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(_, 2n))) == Hp.V.kid(t, 2n) : Maybe<&2, Bk.Term>}
      %Equal.sym(Nat, Nat.add(d, 0n), d, view.nat.add_0(d)) : {Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), _) == Hp.V.kid(t, 2n) : Maybe<&2, Bk.Term>}
      view.mk3.kid2(a => b => u => Bk.Term.Eql{a, b, u}, Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), d), Hp.V.tm(g, x, m, Hp.Fd(4n, m, c), d), t, a => b => u => {==}, eb)
    case 17n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 17, et)
      K.bool.tf({Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) == Hp.V.kid(t, 2n) : Maybe<&2, Bk.Term>},
        (%eg : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; hk))
    case 18n:
      %Equal.sym(U32, Hp.Tg(m, c), 18, view.u32.to_nat_inj(Hp.Tg(m, c), 18, et)) :
        {Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(_, 2n))) == Hp.V.kid(t, 2n) : Maybe<&2, Bk.Term>}
      %Equal.sym(Nat, Nat.add(d, 0n), d, view.nat.add_0(d)) : {Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), _) == Hp.V.kid(t, 2n) : Maybe<&2, Bk.Term>}
      view.mk3.kid2(a => b => u => Bk.Term.Rwt{a, b, u}, Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), 2n+d), Hp.V.tm(g, x, m, Hp.Fd(4n, m, c), d), t, a => b => u => {==}, eb)
    case 19n+p:
      view.maybe.absurd(Bk.Term,
        {Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) == Hp.V.kid(t, 2n) : Maybe<&2, Bk.Term>}, t, eb)

def view.kid.k3(tag: Nat, +g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +q: Bk.Quan, +t: Bk.Term,
  +et: {U32.to_nat(Hp.Tg(m, c)) == tag : Nat},
  +eb: {Hp.V.build(tag, x, m, c, d, q, e2 => Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), e2),
    e3 => Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), e3), e4 => Hp.V.tm(g, x, m, Hp.Fd(4n, m, c), e4)) == Some{t} : Maybe<&2, Bk.Term>},
  +hk: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 2)) == False{} : Bool}) ->
  {Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == Hp.V.kid(t, 3n) : Maybe<&2, Bk.Term>}:
  match tag:
    case 0n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 0, et)
      K.bool.tf({Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == Hp.V.kid(t, 3n) : Maybe<&2, Bk.Term>},
        (%eg : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; hk))
    case 1n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 1, et)
      K.bool.tf({Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == Hp.V.kid(t, 3n) : Maybe<&2, Bk.Term>},
        (%eg : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; hk))
    case 2n:
      %Equal.sym(U32, Hp.Tg(m, c), 2, view.u32.to_nat_inj(Hp.Tg(m, c), 2, et)) :
        {Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(_, 3n))) == Hp.V.kid(t, 3n) : Maybe<&2, Bk.Term>}
      %Equal.sym(Nat, Nat.add(d, 0n), d, view.nat.add_0(d)) : {Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), _) == Hp.V.kid(t, 3n) : Maybe<&2, Bk.Term>}
      view.mk2.kid3(a => b => Bk.Term.Ann{a, b}, Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), d), t, a => b => {==}, eb)
    case 3n:
      %Equal.sym(U32, Hp.Tg(m, c), 3, view.u32.to_nat_inj(Hp.Tg(m, c), 3, et)) :
        {Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(_, 3n))) == Hp.V.kid(t, 3n) : Maybe<&2, Bk.Term>}
      %Equal.sym(Nat, Nat.add(d, 1n), 1n+d, view.nat.add_1(d)) : {Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), _) == Hp.V.kid(t, 3n) : Maybe<&2, Bk.Term>}
      view.mk2.kid3(a => b => Bk.Term.Let{q, a, b}, Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), 1n+d), t, a => b => {==}, eb)
    case 4n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 4, et)
      K.bool.tf({Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == Hp.V.kid(t, 3n) : Maybe<&2, Bk.Term>},
        (%eg : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; hk))
    case 5n:
      %Equal.sym(U32, Hp.Tg(m, c), 5, view.u32.to_nat_inj(Hp.Tg(m, c), 5, et)) :
        {Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(_, 3n))) == Hp.V.kid(t, 3n) : Maybe<&2, Bk.Term>}
      %Equal.sym(Nat, Nat.add(d, 0n), d, view.nat.add_0(d)) : {Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), _) == Hp.V.kid(t, 3n) : Maybe<&2, Bk.Term>}
      view.mk2.kid3(a => b => Bk.Term.Min{a, b}, Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), d), t, a => b => {==}, eb)
    case 6n:
      %Equal.sym(U32, Hp.Tg(m, c), 6, view.u32.to_nat_inj(Hp.Tg(m, c), 6, et)) :
        {Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(_, 3n))) == Hp.V.kid(t, 3n) : Maybe<&2, Bk.Term>}
      %Equal.sym(Nat, Nat.add(d, 1n), 1n+d, view.nat.add_1(d)) : {Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), _) == Hp.V.kid(t, 3n) : Maybe<&2, Bk.Term>}
      view.mk2.kid3(a => b => Bk.Term.All{q, a, b}, Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), 1n+d), t, a => b => {==}, eb)
    case 7n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 7, et)
      K.bool.tf({Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == Hp.V.kid(t, 3n) : Maybe<&2, Bk.Term>},
        (%eg : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; hk))
    case 8n:
      %Equal.sym(U32, Hp.Tg(m, c), 8, view.u32.to_nat_inj(Hp.Tg(m, c), 8, et)) :
        {Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(_, 3n))) == Hp.V.kid(t, 3n) : Maybe<&2, Bk.Term>}
      %Equal.sym(Nat, Nat.add(d, 0n), d, view.nat.add_0(d)) : {Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), _) == Hp.V.kid(t, 3n) : Maybe<&2, Bk.Term>}
      view.mk2.kid3(a => b => Bk.Term.App{q, a, b}, Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), d), t, a => b => {==}, eb)
    case 9n:
      %Equal.sym(U32, Hp.Tg(m, c), 9, view.u32.to_nat_inj(Hp.Tg(m, c), 9, et)) :
        {Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(_, 3n))) == Hp.V.kid(t, 3n) : Maybe<&2, Bk.Term>}
      %Equal.sym(Nat, Nat.add(d, 1n), 1n+d, view.nat.add_1(d)) : {Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), _) == Hp.V.kid(t, 3n) : Maybe<&2, Bk.Term>}
      view.mk2.kid3(a => b => Bk.Term.Sig{q, a, b}, Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), 1n+d), t, a => b => {==}, eb)
    case 10n:
      %Equal.sym(U32, Hp.Tg(m, c), 10, view.u32.to_nat_inj(Hp.Tg(m, c), 10, et)) :
        {Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(_, 3n))) == Hp.V.kid(t, 3n) : Maybe<&2, Bk.Term>}
      %Equal.sym(Nat, Nat.add(d, 0n), d, view.nat.add_0(d)) : {Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), _) == Hp.V.kid(t, 3n) : Maybe<&2, Bk.Term>}
      view.mk2.kid3(a => b => Bk.Term.Tup{q, a, b}, Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), d), t, a => b => {==}, eb)
    case 11n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 11, et)
      K.bool.tf({Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == Hp.V.kid(t, 3n) : Maybe<&2, Bk.Term>},
        (%eg : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; hk))
    case 12n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 12, et)
      K.bool.tf({Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == Hp.V.kid(t, 3n) : Maybe<&2, Bk.Term>},
        (%eg : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; hk))
    case 13n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 13, et)
      K.bool.tf({Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == Hp.V.kid(t, 3n) : Maybe<&2, Bk.Term>},
        (%eg : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; hk))
    case 14n:
      %Equal.sym(U32, Hp.Tg(m, c), 14, view.u32.to_nat_inj(Hp.Tg(m, c), 14, et)) :
        {Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(_, 3n))) == Hp.V.kid(t, 3n) : Maybe<&2, Bk.Term>}
      %Equal.sym(Nat, Nat.add(d, 0n), d, view.nat.add_0(d)) : {Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), _) == Hp.V.kid(t, 3n) : Maybe<&2, Bk.Term>}
      view.mat.kid3(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), d), Hp.V.tm(g, x, m, Hp.Fd(4n, m, c), d), t, eb)
    case 15n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 15, et)
      K.bool.tf({Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == Hp.V.kid(t, 3n) : Maybe<&2, Bk.Term>},
        (%eg : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; hk))
    case 16n:
      %Equal.sym(U32, Hp.Tg(m, c), 16, view.u32.to_nat_inj(Hp.Tg(m, c), 16, et)) :
        {Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(_, 3n))) == Hp.V.kid(t, 3n) : Maybe<&2, Bk.Term>}
      %Equal.sym(Nat, Nat.add(d, 0n), d, view.nat.add_0(d)) : {Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), _) == Hp.V.kid(t, 3n) : Maybe<&2, Bk.Term>}
      view.mk3.kid3(a => b => u => Bk.Term.Eql{a, b, u}, Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), d), Hp.V.tm(g, x, m, Hp.Fd(4n, m, c), d), t, a => b => u => {==}, eb)
    case 17n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 17, et)
      K.bool.tf({Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == Hp.V.kid(t, 3n) : Maybe<&2, Bk.Term>},
        (%eg : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; hk))
    case 18n:
      %Equal.sym(U32, Hp.Tg(m, c), 18, view.u32.to_nat_inj(Hp.Tg(m, c), 18, et)) :
        {Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(_, 3n))) == Hp.V.kid(t, 3n) : Maybe<&2, Bk.Term>}
      %Equal.sym(Nat, Nat.add(d, 2n), 2n+d, view.nat.add_2(d)) : {Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), _) == Hp.V.kid(t, 3n) : Maybe<&2, Bk.Term>}
      view.mk3.kid3(a => b => u => Bk.Term.Rwt{a, b, u}, Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), 2n+d), Hp.V.tm(g, x, m, Hp.Fd(4n, m, c), d), t, a => b => u => {==}, eb)
    case 19n+p:
      view.maybe.absurd(Bk.Term,
        {Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == Hp.V.kid(t, 3n) : Maybe<&2, Bk.Term>}, t, eb)

def view.kid.k4(tag: Nat, +g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +q: Bk.Quan, +t: Bk.Term,
  +et: {U32.to_nat(Hp.Tg(m, c)) == tag : Nat},
  +eb: {Hp.V.build(tag, x, m, c, d, q, e2 => Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), e2),
    e3 => Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), e3), e4 => Hp.V.tm(g, x, m, Hp.Fd(4n, m, c), e4)) == Some{t} : Maybe<&2, Bk.Term>},
  +hk: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 4)) == False{} : Bool}) ->
  {Hp.V.tm(g, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))) == Hp.V.kid(t, 4n) : Maybe<&2, Bk.Term>}:
  match tag:
    case 0n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 0, et)
      K.bool.tf({Hp.V.tm(g, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))) == Hp.V.kid(t, 4n) : Maybe<&2, Bk.Term>},
        (%eg : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 4)) == False{} : Bool}; hk))
    case 1n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 1, et)
      K.bool.tf({Hp.V.tm(g, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))) == Hp.V.kid(t, 4n) : Maybe<&2, Bk.Term>},
        (%eg : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 4)) == False{} : Bool}; hk))
    case 2n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 2, et)
      K.bool.tf({Hp.V.tm(g, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))) == Hp.V.kid(t, 4n) : Maybe<&2, Bk.Term>},
        (%eg : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 4)) == False{} : Bool}; hk))
    case 3n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 3, et)
      K.bool.tf({Hp.V.tm(g, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))) == Hp.V.kid(t, 4n) : Maybe<&2, Bk.Term>},
        (%eg : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 4)) == False{} : Bool}; hk))
    case 4n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 4, et)
      K.bool.tf({Hp.V.tm(g, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))) == Hp.V.kid(t, 4n) : Maybe<&2, Bk.Term>},
        (%eg : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 4)) == False{} : Bool}; hk))
    case 5n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 5, et)
      K.bool.tf({Hp.V.tm(g, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))) == Hp.V.kid(t, 4n) : Maybe<&2, Bk.Term>},
        (%eg : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 4)) == False{} : Bool}; hk))
    case 6n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 6, et)
      K.bool.tf({Hp.V.tm(g, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))) == Hp.V.kid(t, 4n) : Maybe<&2, Bk.Term>},
        (%eg : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 4)) == False{} : Bool}; hk))
    case 7n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 7, et)
      K.bool.tf({Hp.V.tm(g, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))) == Hp.V.kid(t, 4n) : Maybe<&2, Bk.Term>},
        (%eg : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 4)) == False{} : Bool}; hk))
    case 8n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 8, et)
      K.bool.tf({Hp.V.tm(g, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))) == Hp.V.kid(t, 4n) : Maybe<&2, Bk.Term>},
        (%eg : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 4)) == False{} : Bool}; hk))
    case 9n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 9, et)
      K.bool.tf({Hp.V.tm(g, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))) == Hp.V.kid(t, 4n) : Maybe<&2, Bk.Term>},
        (%eg : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 4)) == False{} : Bool}; hk))
    case 10n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 10, et)
      K.bool.tf({Hp.V.tm(g, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))) == Hp.V.kid(t, 4n) : Maybe<&2, Bk.Term>},
        (%eg : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 4)) == False{} : Bool}; hk))
    case 11n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 11, et)
      K.bool.tf({Hp.V.tm(g, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))) == Hp.V.kid(t, 4n) : Maybe<&2, Bk.Term>},
        (%eg : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 4)) == False{} : Bool}; hk))
    case 12n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 12, et)
      K.bool.tf({Hp.V.tm(g, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))) == Hp.V.kid(t, 4n) : Maybe<&2, Bk.Term>},
        (%eg : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 4)) == False{} : Bool}; hk))
    case 13n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 13, et)
      K.bool.tf({Hp.V.tm(g, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))) == Hp.V.kid(t, 4n) : Maybe<&2, Bk.Term>},
        (%eg : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 4)) == False{} : Bool}; hk))
    case 14n:
      %Equal.sym(U32, Hp.Tg(m, c), 14, view.u32.to_nat_inj(Hp.Tg(m, c), 14, et)) :
        {Hp.V.tm(g, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(_, 4n))) == Hp.V.kid(t, 4n) : Maybe<&2, Bk.Term>}
      %Equal.sym(Nat, Nat.add(d, 0n), d, view.nat.add_0(d)) : {Hp.V.tm(g, x, m, Hp.Fd(4n, m, c), _) == Hp.V.kid(t, 4n) : Maybe<&2, Bk.Term>}
      view.mat.kid4(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), d), Hp.V.tm(g, x, m, Hp.Fd(4n, m, c), d), t, eb)
    case 15n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 15, et)
      K.bool.tf({Hp.V.tm(g, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))) == Hp.V.kid(t, 4n) : Maybe<&2, Bk.Term>},
        (%eg : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 4)) == False{} : Bool}; hk))
    case 16n:
      %Equal.sym(U32, Hp.Tg(m, c), 16, view.u32.to_nat_inj(Hp.Tg(m, c), 16, et)) :
        {Hp.V.tm(g, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(_, 4n))) == Hp.V.kid(t, 4n) : Maybe<&2, Bk.Term>}
      %Equal.sym(Nat, Nat.add(d, 0n), d, view.nat.add_0(d)) : {Hp.V.tm(g, x, m, Hp.Fd(4n, m, c), _) == Hp.V.kid(t, 4n) : Maybe<&2, Bk.Term>}
      view.mk3.kid4(a => b => u => Bk.Term.Eql{a, b, u}, Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), d), Hp.V.tm(g, x, m, Hp.Fd(4n, m, c), d), t, a => b => u => {==}, eb)
    case 17n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 17, et)
      K.bool.tf({Hp.V.tm(g, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))) == Hp.V.kid(t, 4n) : Maybe<&2, Bk.Term>},
        (%eg : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 4)) == False{} : Bool}; hk))
    case 18n:
      %Equal.sym(U32, Hp.Tg(m, c), 18, view.u32.to_nat_inj(Hp.Tg(m, c), 18, et)) :
        {Hp.V.tm(g, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(_, 4n))) == Hp.V.kid(t, 4n) : Maybe<&2, Bk.Term>}
      %Equal.sym(Nat, Nat.add(d, 0n), d, view.nat.add_0(d)) : {Hp.V.tm(g, x, m, Hp.Fd(4n, m, c), _) == Hp.V.kid(t, 4n) : Maybe<&2, Bk.Term>}
      view.mk3.kid4(a => b => u => Bk.Term.Rwt{a, b, u}, Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), 2n+d), Hp.V.tm(g, x, m, Hp.Fd(4n, m, c), d), t, a => b => u => {==}, eb)
    case 19n+p:
      view.maybe.absurd(Bk.Term,
        {Hp.V.tm(g, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))) == Hp.V.kid(t, 4n) : Maybe<&2, Bk.Term>}, t, eb)

def view.kid.go(k: Nat, +g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +eb: {Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
    e2 => Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), e2), e3 => Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), e3),
    e4 => Hp.V.tm(g, x, m, Hp.Fd(4n, m, c), e4)) == Some{t} : Maybe<&2, Bk.Term>},
  +hk: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), Hp.V.bit(k))) == False{} : Bool}) ->
  {Hp.V.tm(g, x, m, Hp.Fd(k, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), k))) == Hp.V.kid(t, k) : Maybe<&2, Bk.Term>}:
  match k:
    case 0n:
      view.kid.zero({Hp.V.tm(g, x, m, Hp.Fd(0n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 0n))) == Hp.V.kid(t, 0n) : Maybe<&2, Bk.Term>}, Hp.Tg(m, c), hk)
    case 1n:
      view.kid.zero({Hp.V.tm(g, x, m, Hp.Fd(1n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 1n))) == Hp.V.kid(t, 1n) : Maybe<&2, Bk.Term>}, Hp.Tg(m, c), hk)
    case 2n:
      view.kid.k2(U32.to_nat(Hp.Tg(m, c)), g, x, m, c, d, Hp.V.quan(Hp.Qn(m, c)), t, {==}, eb, hk)
    case 3n:
      view.kid.k3(U32.to_nat(Hp.Tg(m, c)), g, x, m, c, d, Hp.V.quan(Hp.Qn(m, c)), t, {==}, eb, hk)
    case 4n:
      view.kid.k4(U32.to_nat(Hp.Tg(m, c)), g, x, m, c, d, Hp.V.quan(Hp.Qn(m, c)), t, {==}, eb, hk)
    case 5n+p:
      view.kid.zero({Hp.V.tm(g, x, m, Hp.Fd(5n+p, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 5n+p))) == Hp.V.kid(t, 5n+p) : Maybe<&2, Bk.Term>}, Hp.Tg(m, c), hk)

def Hp.view.kid(g, x, m, c, d, k, t, e, hk):
  +rb = Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
    e2 => Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), e2),
    e3 => Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), e3),
    e4 => Hp.V.tm(g, x, m, Hp.Fd(4n, m, c), e4))
  +eb = Pair.fst({rb == Some{t} : Maybe<&2, Bk.Term>}, {Hp.V.chk(x, m, c, d, t) == True{} : Bool},
    Pair.snd({U32.is_zero(c) == False{} : Bool},
      Pair({rb == Some{t} : Maybe<&2, Bk.Term>}, {Hp.V.chk(x, m, c, d, t) == True{} : Bool}),
      view.keep.ok(U32.is_zero(c), rb, x, m, c, d, t, e)))
  view.kid.go(k, g, x, m, c, d, t, eb, hk)

# view.more helpers and law
# -------------------------

def view.mk1.mono(k: Bk.Term -> Bk.Term, r: Maybe<&2, Bk.Term>, +s: Maybe<&2, Bk.Term>, +t: Bk.Term,
  ih: @a: Bk.Term -> {r == Some{a} : Maybe<&2, Bk.Term>} -> {s == Some{a} : Maybe<&2, Bk.Term>},
  +e: {Hp.V.mk1(k, r) == Some{t} : Maybe<&2, Bk.Term>}) -> {Hp.V.mk1(k, s) == Some{t} : Maybe<&2, Bk.Term>}:
  match r:
    case Some{+a}:
      %Equal.sym(Maybe<&2, Bk.Term>, s, Some{a}, ih(a, {==})) : {Hp.V.mk1(k, _) == Some{t} : Maybe<&2, Bk.Term>}
      e
    case None{}:
      view.maybe.absurd(Bk.Term, {Hp.V.mk1(k, s) == Some{t} : Maybe<&2, Bk.Term>}, t, e)

def view.mk2.mono(k: Bk.Term -> Bk.Term -> Bk.Term, r1: Maybe<&2, Bk.Term>, r2: Maybe<&2, Bk.Term>,
  +s1: Maybe<&2, Bk.Term>, +s2: Maybe<&2, Bk.Term>, +t: Bk.Term,
  ih1: @a: Bk.Term -> {r1 == Some{a} : Maybe<&2, Bk.Term>} -> {s1 == Some{a} : Maybe<&2, Bk.Term>},
  ih2: @b: Bk.Term -> {r2 == Some{b} : Maybe<&2, Bk.Term>} -> {s2 == Some{b} : Maybe<&2, Bk.Term>},
  +e: {Hp.V.mk2(k, r1, r2) == Some{t} : Maybe<&2, Bk.Term>}) -> {Hp.V.mk2(k, s1, s2) == Some{t} : Maybe<&2, Bk.Term>}:
  match r1 r2:
    case Some{+a} Some{+b}:
      %Equal.sym(Maybe<&2, Bk.Term>, s1, Some{a}, ih1(a, {==})) : {Hp.V.mk2(k, _, s2) == Some{t} : Maybe<&2, Bk.Term>}
      %Equal.sym(Maybe<&2, Bk.Term>, s2, Some{b}, ih2(b, {==})) : {Hp.V.mk2(k, Some{a}, _) == Some{t} : Maybe<&2, Bk.Term>}
      e
    case Some{_} None{}:
      view.maybe.absurd(Bk.Term, {Hp.V.mk2(k, s1, s2) == Some{t} : Maybe<&2, Bk.Term>}, t, e)
    case None{} _:
      view.maybe.absurd(Bk.Term, {Hp.V.mk2(k, s1, s2) == Some{t} : Maybe<&2, Bk.Term>}, t, e)

def view.mk3.mono(k: Bk.Term -> Bk.Term -> Bk.Term -> Bk.Term, r1: Maybe<&2, Bk.Term>, r2: Maybe<&2, Bk.Term>, r3: Maybe<&2, Bk.Term>,
  +s1: Maybe<&2, Bk.Term>, +s2: Maybe<&2, Bk.Term>, +s3: Maybe<&2, Bk.Term>, +t: Bk.Term,
  ih1: @a: Bk.Term -> {r1 == Some{a} : Maybe<&2, Bk.Term>} -> {s1 == Some{a} : Maybe<&2, Bk.Term>},
  ih2: @b: Bk.Term -> {r2 == Some{b} : Maybe<&2, Bk.Term>} -> {s2 == Some{b} : Maybe<&2, Bk.Term>},
  ih3: @c: Bk.Term -> {r3 == Some{c} : Maybe<&2, Bk.Term>} -> {s3 == Some{c} : Maybe<&2, Bk.Term>},
  +e: {Hp.V.mk3(k, r1, r2, r3) == Some{t} : Maybe<&2, Bk.Term>}) -> {Hp.V.mk3(k, s1, s2, s3) == Some{t} : Maybe<&2, Bk.Term>}:
  match r1 r2 r3:
    case Some{+a} Some{+b} Some{+c}:
      %Equal.sym(Maybe<&2, Bk.Term>, s1, Some{a}, ih1(a, {==})) : {Hp.V.mk3(k, _, s2, s3) == Some{t} : Maybe<&2, Bk.Term>}
      %Equal.sym(Maybe<&2, Bk.Term>, s2, Some{b}, ih2(b, {==})) : {Hp.V.mk3(k, Some{a}, _, s3) == Some{t} : Maybe<&2, Bk.Term>}
      %Equal.sym(Maybe<&2, Bk.Term>, s3, Some{c}, ih3(c, {==})) : {Hp.V.mk3(k, Some{a}, Some{b}, _) == Some{t} : Maybe<&2, Bk.Term>}
      e
    case Some{_} Some{_} None{}:
      view.maybe.absurd(Bk.Term, {Hp.V.mk3(k, s1, s2, s3) == Some{t} : Maybe<&2, Bk.Term>}, t, e)
    case Some{_} None{} _:
      view.maybe.absurd(Bk.Term, {Hp.V.mk3(k, s1, s2, s3) == Some{t} : Maybe<&2, Bk.Term>}, t, e)
    case None{} _ _:
      view.maybe.absurd(Bk.Term, {Hp.V.mk3(k, s1, s2, s3) == Some{t} : Maybe<&2, Bk.Term>}, t, e)

def view.mat.mono(n: Maybe<&2, List<&2, Word(8n)>>, r1: Maybe<&2, Bk.Term>, r2: Maybe<&2, Bk.Term>,
  +s1: Maybe<&2, Bk.Term>, +s2: Maybe<&2, Bk.Term>, +t: Bk.Term,
  ih1: @a: Bk.Term -> {r1 == Some{a} : Maybe<&2, Bk.Term>} -> {s1 == Some{a} : Maybe<&2, Bk.Term>},
  ih2: @b: Bk.Term -> {r2 == Some{b} : Maybe<&2, Bk.Term>} -> {s2 == Some{b} : Maybe<&2, Bk.Term>},
  +e: {Hp.V.mat(n, r1, r2) == Some{t} : Maybe<&2, Bk.Term>}) -> {Hp.V.mat(n, s1, s2) == Some{t} : Maybe<&2, Bk.Term>}:
  match n r1 r2:
    case Some{+k} Some{+a} Some{+b}:
      %Equal.sym(Maybe<&2, Bk.Term>, s1, Some{a}, ih1(a, {==})) : {Hp.V.mat(Some{k}, _, s2) == Some{t} : Maybe<&2, Bk.Term>}
      %Equal.sym(Maybe<&2, Bk.Term>, s2, Some{b}, ih2(b, {==})) : {Hp.V.mat(Some{k}, Some{a}, _) == Some{t} : Maybe<&2, Bk.Term>}
      e
    case Some{_} Some{_} None{}:
      view.maybe.absurd(Bk.Term, {Hp.V.mat(n, s1, s2) == Some{t} : Maybe<&2, Bk.Term>}, t, e)
    case Some{_} None{} _:
      view.maybe.absurd(Bk.Term, {Hp.V.mat(n, s1, s2) == Some{t} : Maybe<&2, Bk.Term>}, t, e)
    case None{} _ _:
      view.maybe.absurd(Bk.Term, {Hp.V.mat(n, s1, s2) == Some{t} : Maybe<&2, Bk.Term>}, t, e)

def view.build.mono(tag: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +q: Bk.Quan,
  r2: Nat -> Maybe<&2, Bk.Term>, r3: Nat -> Maybe<&2, Bk.Term>, r4: Nat -> Maybe<&2, Bk.Term>,
  s2: Nat -> Maybe<&2, Bk.Term>, s3: Nat -> Maybe<&2, Bk.Term>, s4: Nat -> Maybe<&2, Bk.Term>, +t: Bk.Term,
  h2: @e: Nat -> @a: Bk.Term -> {r2(e) == Some{a} : Maybe<&2, Bk.Term>} -> {s2(e) == Some{a} : Maybe<&2, Bk.Term>},
  h3: @e: Nat -> @a: Bk.Term -> {r3(e) == Some{a} : Maybe<&2, Bk.Term>} -> {s3(e) == Some{a} : Maybe<&2, Bk.Term>},
  h4: @e: Nat -> @a: Bk.Term -> {r4(e) == Some{a} : Maybe<&2, Bk.Term>} -> {s4(e) == Some{a} : Maybe<&2, Bk.Term>},
  +eb: {Hp.V.build(tag, x, m, c, d, q, r2, r3, r4) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.build(tag, x, m, c, d, q, s2, s3, s4) == Some{t} : Maybe<&2, Bk.Term>}:
  match tag:
    case 0n:
      eb
    case 1n:
      eb
    case 2n:
      view.mk2.mono(a => b => Bk.Term.Ann{a, b}, r2(d), r3(d), s2(d), s3(d), t, h2(d), h3(d), eb)
    case 3n:
      view.mk2.mono(a => b => Bk.Term.Let{q, a, b}, r2(d), r3(1n+d), s2(d), s3(1n+d), t, h2(d), h3(1n+d), eb)
    case 4n:
      view.mk1.mono(a => Bk.Term.Typ{a}, r2(d), s2(d), t, h2(d), eb)
    case 5n:
      view.mk2.mono(a => b => Bk.Term.Min{a, b}, r2(d), r3(d), s2(d), s3(d), t, h2(d), h3(d), eb)
    case 6n:
      view.mk2.mono(a => b => Bk.Term.All{q, a, b}, r2(d), r3(1n+d), s2(d), s3(1n+d), t, h2(d), h3(1n+d), eb)
    case 7n:
      view.mk1.mono(a => Bk.Term.Lam{q, a}, r2(1n+d), s2(1n+d), t, h2(1n+d), eb)
    case 8n:
      view.mk2.mono(a => b => Bk.Term.App{q, a, b}, r2(d), r3(d), s2(d), s3(d), t, h2(d), h3(d), eb)
    case 9n:
      view.mk2.mono(a => b => Bk.Term.Sig{q, a, b}, r2(d), r3(1n+d), s2(d), s3(1n+d), t, h2(d), h3(1n+d), eb)
    case 10n:
      view.mk2.mono(a => b => Bk.Term.Tup{q, a, b}, r2(d), r3(d), s2(d), s3(d), t, h2(d), h3(d), eb)
    case 11n:
      view.mk1.mono(a => Bk.Term.Prj{a}, r2(d), s2(d), t, h2(d), eb)
    case 12n:
      eb
    case 13n:
      eb
    case 14n:
      view.mat.mono(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), r3(d), r4(d), s3(d), s4(d), t, h3(d), h4(d), eb)
    case 15n:
      eb
    case 16n:
      view.mk3.mono(a => b => u => Bk.Term.Eql{a, b, u}, r2(d), r3(d), r4(d), s2(d), s3(d), s4(d), t, h2(d), h3(d), h4(d), eb)
    case 17n:
      eb
    case 18n:
      view.mk3.mono(a => b => u => Bk.Term.Rwt{a, b, u}, r2(d), r3(2n+d), r4(d), s2(d), s3(2n+d), s4(d), t, h2(d), h3(2n+d), h4(d), eb)
    case 19n+p:
      eb

def Hp.view.more(g, h, x, m, c, d, t, e):
  match g:
    case 0n:
      view.maybe.absurd(Bk.Term, {Hp.V.tm(Nat.add(0n, h), x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}, t, e)
    case 1n+f:
      +rb = Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
        e2 => Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), e2),
        e3 => Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), e3),
        e4 => Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), e4))
      +sb = Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
        e2 => Hp.V.tm(Nat.add(f, h), x, m, Hp.Fd(2n, m, c), e2),
        e3 => Hp.V.tm(Nat.add(f, h), x, m, Hp.Fd(3n, m, c), e3),
        e4 => Hp.V.tm(Nat.add(f, h), x, m, Hp.Fd(4n, m, c), e4))
      +hz = view.keep.zero(U32.is_zero(c), rb, x, m, c, d, t, e)
      +eb = view.keep.build(U32.is_zero(c), rb, x, m, c, d, t, e)
      +hc = view.keep.chk(U32.is_zero(c), rb, x, m, c, d, t, e)
      +esb = view.build.mono(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
        e2 => Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), e2),
        e3 => Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), e3),
        e4 => Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), e4),
        e2 => Hp.V.tm(Nat.add(f, h), x, m, Hp.Fd(2n, m, c), e2),
        e3 => Hp.V.tm(Nat.add(f, h), x, m, Hp.Fd(3n, m, c), e3),
        e4 => Hp.V.tm(Nat.add(f, h), x, m, Hp.Fd(4n, m, c), e4), t,
        e2 => a => er => Hp.view.more(f, h, x, m, Hp.Fd(2n, m, c), e2, a, er),
        e3 => a => er => Hp.view.more(f, h, x, m, Hp.Fd(3n, m, c), e3, a, er),
        e4 => a => er => Hp.view.more(f, h, x, m, Hp.Fd(4n, m, c), e4, a, er), eb)
      view.keep.of(U32.is_zero(c), sb, x, m, c, d, t, hz, esb, hc)

# V.chk helpers
# -------------

def view.chk.c123456(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +h: {Hp.V.chk(x, m, c, d, t) == True{} : Bool}) ->
  {Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) && Hp.V.q.ok(Hp.Qn(m, c), t) &&
    Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), d, t) && Hp.V.fv.ok(m, c) == True{} : Bool}:
  K.bool.and_l(
    Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
      (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) && Hp.V.q.ok(Hp.Qn(m, c), t) &&
      Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), d, t) && Hp.V.fv.ok(m, c),
    Hp.V.st.ok(m, c), h)

def view.chk.st(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +h: {Hp.V.chk(x, m, c, d, t) == True{} : Bool}) -> {Hp.V.st.ok(m, c) == True{} : Bool}:
  K.bool.and_r(
    Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
      (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) && Hp.V.q.ok(Hp.Qn(m, c), t) &&
      Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), d, t) && Hp.V.fv.ok(m, c),
    Hp.V.st.ok(m, c), h)

def view.chk.fv(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +h: {Hp.V.chk(x, m, c, d, t) == True{} : Bool}) -> {Hp.V.fv.ok(m, c) == True{} : Bool}:
  K.bool.and_r(
    Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
      (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) && Hp.V.q.ok(Hp.Qn(m, c), t) &&
      Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), d, t),
    Hp.V.fv.ok(m, c), view.chk.c123456(x, m, c, d, t, h))

def view.chk.c12345(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +h: {Hp.V.chk(x, m, c, d, t) == True{} : Bool}) ->
  {Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) && Hp.V.q.ok(Hp.Qn(m, c), t) &&
    Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), d, t) == True{} : Bool}:
  K.bool.and_l(
    Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
      (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) && Hp.V.q.ok(Hp.Qn(m, c), t) &&
      Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), d, t),
    Hp.V.fv.ok(m, c), view.chk.c123456(x, m, c, d, t, h))

def view.chk.c1234(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +h: {Hp.V.chk(x, m, c, d, t) == True{} : Bool}) ->
  {Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) && Hp.V.q.ok(Hp.Qn(m, c), t) == True{} : Bool}:
  K.bool.and_l(
    Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
      (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) && Hp.V.q.ok(Hp.Qn(m, c), t),
    Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), d, t), view.chk.c12345(x, m, c, d, t, h))

def view.chk.build_f(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +h: {Hp.V.chk(x, m, c, d, t) == True{} : Bool}) -> {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool}:
  +h123 = K.bool.and_l(
    Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
      (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})),
    Hp.V.q.ok(Hp.Qn(m, c), t), view.chk.c1234(x, m, c, d, t, h))
  +h12 = K.bool.and_l(
    Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)),
    Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{}), h123)
  K.bool.not_t(Hp.Fl(m, c, Mc.F.build()),
    K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())), Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)), h12))

def view.mask.no_build(+m: Cr.Cir.Cells, +c: U32, +hb: {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool}) ->
  {Hp.V.mask(m, c) == Hs.Tbl.mask(Hp.Tg(m, c)) : U32}:
  %Equal.sym(Bool, Hp.Fl(m, c, Mc.F.build()), False{}, hb) :
    {Bool.pick(U32, _, U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 57344), 13n))),
      Hs.Tbl.mask(Hp.Tg(m, c))) == Hs.Tbl.mask(Hp.Tg(m, c)) : U32}
  {==}

def view.chk.map(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +d2: Nat, +t: Bk.Term, +t2: Bk.Term,
  +h: {Hp.V.chk(x, m, c, d, t) == True{} : Bool},
  +hd: {El.Term.is_data(t2) == El.Term.is_data(t) : Bool},
  +hv: {El.Eval.vals(Hp.Cx.ds(x), t2, False{}) == El.Eval.vals(Hp.Cx.ds(x), t, False{}) : Bool},
  +hq: {Hp.V.q.ok(Hp.Qn(m, c), t2) == Hp.V.q.ok(Hp.Qn(m, c), t) : Bool},
  +hl: {Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), d2, t2) == True{} : Bool}) ->
  {Hp.V.chk(x, m, c, d2, t2) == True{} : Bool}:
  +h1234 = view.chk.c1234(x, m, c, d, t, h)
  +h1234b =
    {(%Equal.sym(Bool, El.Term.is_data(t2), El.Term.is_data(t), hd) :
      {Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), _) &&
        (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t2, False{})) && Hp.V.q.ok(Hp.Qn(m, c), t2) == True{} : Bool};
    (%Equal.sym(Bool, El.Eval.vals(Hp.Cx.ds(x), t2, False{}), El.Eval.vals(Hp.Cx.ds(x), t, False{}), hv) :
      {Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
        (Bool.not(Hp.Fl(m, c, Mc.F.value())) || _) && Hp.V.q.ok(Hp.Qn(m, c), t2) == True{} : Bool};
    (%Equal.sym(Bool, Hp.V.q.ok(Hp.Qn(m, c), t2), Hp.V.q.ok(Hp.Qn(m, c), t), hq) :
      {Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
        (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) && _ == True{} : Bool};
    h1234))) :
      {Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t2)) &&
        (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t2, False{})) && Hp.V.q.ok(Hp.Qn(m, c), t2) == True{} : Bool}}
  +h12345b = K.bool.and_i(
    Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t2)) &&
      (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t2, False{})) && Hp.V.q.ok(Hp.Qn(m, c), t2),
    Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), d2, t2), h1234b, hl)
  +h123456b = K.bool.and_i(
    Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t2)) &&
      (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t2, False{})) && Hp.V.q.ok(Hp.Qn(m, c), t2) &&
      Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), d2, t2),
    Hp.V.fv.ok(m, c), h12345b, view.chk.fv(x, m, c, d, t, h))
  K.bool.and_i(
    Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t2)) &&
      (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t2, False{})) && Hp.V.q.ok(Hp.Qn(m, c), t2) &&
      Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), d2, t2) && Hp.V.fv.ok(m, c),
    Hp.V.st.ok(m, c), h123456b, view.chk.st(x, m, c, d, t, h))

# view.frame helpers and law
# --------------------------

def view.keep.build_true(zero: Bool, r: Maybe<&2, Bk.Term>, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat,
  +hb: {Hp.Fl(m, c, Mc.F.build()) == True{} : Bool}) -> {Hp.V.keep(zero, r, x, m, c, d) == None{} : Maybe<&2, Bk.Term>}:
  match zero r:
    case False{} Some{+t}:
      %Equal.sym(Bool, Hp.Fl(m, c, Mc.F.build()), True{}, hb) :
        {Bool.pick(Maybe<&2, Bk.Term>, Bool.not(_) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
          (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) && Hp.V.q.ok(Hp.Qn(m, c), t) &&
          Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), d, t) && Hp.V.fv.ok(m, c) && Hp.V.st.ok(m, c),
          Some{t}, None{}) == None{} : Maybe<&2, Bk.Term>}
      {==}
    case False{} None{}:
      {==}
    case True{} _:
      {==}

def view.mk1.cong(k: Bk.Term -> Bk.Term, +a1: Maybe<&2, Bk.Term>, +a2: Maybe<&2, Bk.Term>,
  +ea: {a1 == a2 : Maybe<&2, Bk.Term>}) -> {Hp.V.mk1(k, a1) == Hp.V.mk1(k, a2) : Maybe<&2, Bk.Term>}:
  %ea : {Hp.V.mk1(k, a1) == Hp.V.mk1(k, _) : Maybe<&2, Bk.Term>}
  {==}

def view.mk2.cong(k: Bk.Term -> Bk.Term -> Bk.Term, +a1: Maybe<&2, Bk.Term>, +a2: Maybe<&2, Bk.Term>,
  +b1: Maybe<&2, Bk.Term>, +b2: Maybe<&2, Bk.Term>,
  +ea: {a1 == a2 : Maybe<&2, Bk.Term>}, +eb: {b1 == b2 : Maybe<&2, Bk.Term>}) ->
  {Hp.V.mk2(k, a1, b1) == Hp.V.mk2(k, a2, b2) : Maybe<&2, Bk.Term>}:
  %ea : {Hp.V.mk2(k, a1, b1) == Hp.V.mk2(k, _, b2) : Maybe<&2, Bk.Term>}
  %eb : {Hp.V.mk2(k, a1, b1) == Hp.V.mk2(k, a1, _) : Maybe<&2, Bk.Term>}
  {==}

def view.mk3.cong(k: Bk.Term -> Bk.Term -> Bk.Term -> Bk.Term, +a1: Maybe<&2, Bk.Term>, +a2: Maybe<&2, Bk.Term>,
  +b1: Maybe<&2, Bk.Term>, +b2: Maybe<&2, Bk.Term>, +c1: Maybe<&2, Bk.Term>, +c2: Maybe<&2, Bk.Term>,
  +ea: {a1 == a2 : Maybe<&2, Bk.Term>}, +eb: {b1 == b2 : Maybe<&2, Bk.Term>}, +ec: {c1 == c2 : Maybe<&2, Bk.Term>}) ->
  {Hp.V.mk3(k, a1, b1, c1) == Hp.V.mk3(k, a2, b2, c2) : Maybe<&2, Bk.Term>}:
  %ea : {Hp.V.mk3(k, a1, b1, c1) == Hp.V.mk3(k, _, b2, c2) : Maybe<&2, Bk.Term>}
  %eb : {Hp.V.mk3(k, a1, b1, c1) == Hp.V.mk3(k, a1, _, c2) : Maybe<&2, Bk.Term>}
  %ec : {Hp.V.mk3(k, a1, b1, c1) == Hp.V.mk3(k, a1, b1, _) : Maybe<&2, Bk.Term>}
  {==}

def view.mat.cong(+n1: Maybe<&2, List<&2, Word(8n)>>, +n2: Maybe<&2, List<&2, Word(8n)>>,
  +a1: Maybe<&2, Bk.Term>, +a2: Maybe<&2, Bk.Term>, +b1: Maybe<&2, Bk.Term>, +b2: Maybe<&2, Bk.Term>,
  +en: {n1 == n2 : Maybe<&2, List<&2, Word(8n)>>}, +ea: {a1 == a2 : Maybe<&2, Bk.Term>}, +eb: {b1 == b2 : Maybe<&2, Bk.Term>}) ->
  {Hp.V.mat(n1, a1, b1) == Hp.V.mat(n2, a2, b2) : Maybe<&2, Bk.Term>}:
  %en : {Hp.V.mat(n1, a1, b1) == Hp.V.mat(_, a2, b2) : Maybe<&2, Bk.Term>}
  %ea : {Hp.V.mat(n1, a1, b1) == Hp.V.mat(n1, _, b2) : Maybe<&2, Bk.Term>}
  %eb : {Hp.V.mat(n1, a1, b1) == Hp.V.mat(n1, a1, _) : Maybe<&2, Bk.Term>}
  {==}

def view.mat.none(n: Maybe<&2, List<&2, Word(8n)>>) -> {Hp.V.mat(n, None{}, None{}) == None{} : Maybe<&2, Bk.Term>}:
  match n:
    case Some{_}:
      {==}
    case None{}:
      {==}

def view.build.zero_mask(tag: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +q: Bk.Quan, +t: Bk.Term,
  +et: {U32.to_nat(Hp.Tg(m, c)) == tag : Nat},
  +eb: {Hp.V.build(tag, x, m, c, d, q, e2 => None{}, e3 => None{}, e4 => None{}) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hs.Tbl.mask(Hp.Tg(m, c)) == 0 : U32}:
  match tag:
    case 0n:
      %Equal.sym(U32, Hp.Tg(m, c), 0, view.u32.to_nat_inj(Hp.Tg(m, c), 0, et)) : {Hs.Tbl.mask(_) == 0 : U32}
      {==}
    case 1n:
      %Equal.sym(U32, Hp.Tg(m, c), 1, view.u32.to_nat_inj(Hp.Tg(m, c), 1, et)) : {Hs.Tbl.mask(_) == 0 : U32}
      {==}
    case 2n:
      view.maybe.absurd(Bk.Term, {Hs.Tbl.mask(Hp.Tg(m, c)) == 0 : U32}, t, eb)
    case 3n:
      view.maybe.absurd(Bk.Term, {Hs.Tbl.mask(Hp.Tg(m, c)) == 0 : U32}, t, eb)
    case 4n:
      view.maybe.absurd(Bk.Term, {Hs.Tbl.mask(Hp.Tg(m, c)) == 0 : U32}, t, eb)
    case 5n:
      view.maybe.absurd(Bk.Term, {Hs.Tbl.mask(Hp.Tg(m, c)) == 0 : U32}, t, eb)
    case 6n:
      view.maybe.absurd(Bk.Term, {Hs.Tbl.mask(Hp.Tg(m, c)) == 0 : U32}, t, eb)
    case 7n:
      view.maybe.absurd(Bk.Term, {Hs.Tbl.mask(Hp.Tg(m, c)) == 0 : U32}, t, eb)
    case 8n:
      view.maybe.absurd(Bk.Term, {Hs.Tbl.mask(Hp.Tg(m, c)) == 0 : U32}, t, eb)
    case 9n:
      view.maybe.absurd(Bk.Term, {Hs.Tbl.mask(Hp.Tg(m, c)) == 0 : U32}, t, eb)
    case 10n:
      view.maybe.absurd(Bk.Term, {Hs.Tbl.mask(Hp.Tg(m, c)) == 0 : U32}, t, eb)
    case 11n:
      view.maybe.absurd(Bk.Term, {Hs.Tbl.mask(Hp.Tg(m, c)) == 0 : U32}, t, eb)
    case 12n:
      %Equal.sym(U32, Hp.Tg(m, c), 12, view.u32.to_nat_inj(Hp.Tg(m, c), 12, et)) : {Hs.Tbl.mask(_) == 0 : U32}
      {==}
    case 13n:
      %Equal.sym(U32, Hp.Tg(m, c), 13, view.u32.to_nat_inj(Hp.Tg(m, c), 13, et)) : {Hs.Tbl.mask(_) == 0 : U32}
      {==}
    case 14n:
      view.maybe.absurd(Bk.Term, {Hs.Tbl.mask(Hp.Tg(m, c)) == 0 : U32}, t,
        (%view.mat.none(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c))) : {_ == Some{t} : Maybe<&2, Bk.Term>}; eb))
    case 15n:
      %Equal.sym(U32, Hp.Tg(m, c), 15, view.u32.to_nat_inj(Hp.Tg(m, c), 15, et)) : {Hs.Tbl.mask(_) == 0 : U32}
      {==}
    case 16n:
      view.maybe.absurd(Bk.Term, {Hs.Tbl.mask(Hp.Tg(m, c)) == 0 : U32}, t, eb)
    case 17n:
      %Equal.sym(U32, Hp.Tg(m, c), 17, view.u32.to_nat_inj(Hp.Tg(m, c), 17, et)) : {Hs.Tbl.mask(_) == 0 : U32}
      {==}
    case 18n:
      view.maybe.absurd(Bk.Term, {Hs.Tbl.mask(Hp.Tg(m, c)) == 0 : U32}, t, eb)
    case 19n+p:
      view.maybe.absurd(Bk.Term, {Hs.Tbl.mask(Hp.Tg(m, c)) == 0 : U32}, t, eb)

def view.frame.build(tag: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +d: Nat, +q: Bk.Quan,
  r2: Nat -> Maybe<&2, Bk.Term>, r3: Nat -> Maybe<&2, Bk.Term>, r4: Nat -> Maybe<&2, Bk.Term>,
  s2: Nat -> Maybe<&2, Bk.Term>, s3: Nat -> Maybe<&2, Bk.Term>, s4: Nat -> Maybe<&2, Bk.Term>,
  +et: {U32.to_nat(Hp.Tg(m, c)) == tag : Nat},
  +efv: {Hp.Fv(m2, c) == Hp.Fv(m, c) : U32}, +e2: {Hp.Fd(2n, m2, c) == Hp.Fd(2n, m, c) : U32},
  h2: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 1)) == False{} : Bool} -> @e: Nat -> {s2(e) == r2(e) : Maybe<&2, Bk.Term>},
  h3: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 2)) == False{} : Bool} -> @e: Nat -> {s3(e) == r3(e) : Maybe<&2, Bk.Term>},
  h4: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 4)) == False{} : Bool} -> @e: Nat -> {s4(e) == r4(e) : Maybe<&2, Bk.Term>}) ->
  {Hp.V.build(tag, x, m2, c, d, q, s2, s3, s4) == Hp.V.build(tag, x, m, c, d, q, r2, r3, r4) : Maybe<&2, Bk.Term>}:
  match tag:
    case 0n:
      %Equal.sym(U32, Hp.Fv(m2, c), Hp.Fv(m, c), efv) :
        {Some{Bk.Term.Var{Bool.pick(Nat, U32.is_zero(_), d, U32.to_nat(Hp.Fd(2n, m2, c)))}} ==
          Some{Bk.Term.Var{Bool.pick(Nat, U32.is_zero(Hp.Fv(m, c)), d, U32.to_nat(Hp.Fd(2n, m, c)))}} : Maybe<&2, Bk.Term>}
      %Equal.sym(U32, Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c), e2) :
        {Some{Bk.Term.Var{Bool.pick(Nat, U32.is_zero(Hp.Fv(m, c)), d, U32.to_nat(_))}} ==
          Some{Bk.Term.Var{Bool.pick(Nat, U32.is_zero(Hp.Fv(m, c)), d, U32.to_nat(Hp.Fd(2n, m, c)))}} : Maybe<&2, Bk.Term>}
      {==}
    case 1n:
      {==}
    case 2n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 2, et)
      view.mk2.cong(a => b => Bk.Term.Ann{a, b}, s2(d), r2(d), s3(d), r3(d),
        h2((%Equal.sym(U32, Hp.Tg(m, c), 2, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==}), d),
        h3((%Equal.sym(U32, Hp.Tg(m, c), 2, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; {==}), d))
    case 3n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 3, et)
      view.mk2.cong(a => b => Bk.Term.Let{q, a, b}, s2(d), r2(d), s3(1n+d), r3(1n+d),
        h2((%Equal.sym(U32, Hp.Tg(m, c), 3, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==}), d),
        h3((%Equal.sym(U32, Hp.Tg(m, c), 3, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; {==}), 1n+d))
    case 4n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 4, et)
      view.mk1.cong(a => Bk.Term.Typ{a}, s2(d), r2(d),
        h2((%Equal.sym(U32, Hp.Tg(m, c), 4, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==}), d))
    case 5n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 5, et)
      view.mk2.cong(a => b => Bk.Term.Min{a, b}, s2(d), r2(d), s3(d), r3(d),
        h2((%Equal.sym(U32, Hp.Tg(m, c), 5, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==}), d),
        h3((%Equal.sym(U32, Hp.Tg(m, c), 5, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; {==}), d))
    case 6n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 6, et)
      view.mk2.cong(a => b => Bk.Term.All{q, a, b}, s2(d), r2(d), s3(1n+d), r3(1n+d),
        h2((%Equal.sym(U32, Hp.Tg(m, c), 6, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==}), d),
        h3((%Equal.sym(U32, Hp.Tg(m, c), 6, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; {==}), 1n+d))
    case 7n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 7, et)
      view.mk1.cong(a => Bk.Term.Lam{q, a}, s2(1n+d), r2(1n+d),
        h2((%Equal.sym(U32, Hp.Tg(m, c), 7, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==}), 1n+d))
    case 8n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 8, et)
      view.mk2.cong(a => b => Bk.Term.App{q, a, b}, s2(d), r2(d), s3(d), r3(d),
        h2((%Equal.sym(U32, Hp.Tg(m, c), 8, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==}), d),
        h3((%Equal.sym(U32, Hp.Tg(m, c), 8, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; {==}), d))
    case 9n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 9, et)
      view.mk2.cong(a => b => Bk.Term.Sig{q, a, b}, s2(d), r2(d), s3(1n+d), r3(1n+d),
        h2((%Equal.sym(U32, Hp.Tg(m, c), 9, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==}), d),
        h3((%Equal.sym(U32, Hp.Tg(m, c), 9, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; {==}), 1n+d))
    case 10n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 10, et)
      view.mk2.cong(a => b => Bk.Term.Tup{q, a, b}, s2(d), r2(d), s3(d), r3(d),
        h2((%Equal.sym(U32, Hp.Tg(m, c), 10, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==}), d),
        h3((%Equal.sym(U32, Hp.Tg(m, c), 10, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; {==}), d))
    case 11n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 11, et)
      view.mk1.cong(a => Bk.Term.Prj{a}, s2(d), r2(d),
        h2((%Equal.sym(U32, Hp.Tg(m, c), 11, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==}), d))
    case 12n:
      {==}
    case 13n:
      Equal.cong(U32, Maybe<&2, Bk.Term>, z => Hp.V.lab(Hp.V.name(Hp.Cx.ks(x), z)), Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c), e2)
    case 14n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 14, et)
      view.mat.cong(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m2, c)), Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)),
        s3(d), r3(d), s4(d), r4(d),
        Equal.cong(U32, Maybe<&2, List<&2, Word(8n)>>, z => Hp.V.name(Hp.Cx.ks(x), z), Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c), e2),
        h3((%Equal.sym(U32, Hp.Tg(m, c), 14, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; {==}), d),
        h4((%Equal.sym(U32, Hp.Tg(m, c), 14, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 4)) == False{} : Bool}; {==}), d))
    case 15n:
      {==}
    case 16n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 16, et)
      view.mk3.cong(a => b => u => Bk.Term.Eql{a, b, u}, s2(d), r2(d), s3(d), r3(d), s4(d), r4(d),
        h2((%Equal.sym(U32, Hp.Tg(m, c), 16, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==}), d),
        h3((%Equal.sym(U32, Hp.Tg(m, c), 16, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; {==}), d),
        h4((%Equal.sym(U32, Hp.Tg(m, c), 16, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 4)) == False{} : Bool}; {==}), d))
    case 17n:
      {==}
    case 18n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 18, et)
      view.mk3.cong(a => b => u => Bk.Term.Rwt{a, b, u}, s2(d), r2(d), s3(2n+d), r3(2n+d), s4(d), r4(d),
        h2((%Equal.sym(U32, Hp.Tg(m, c), 18, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==}), d),
        h3((%Equal.sym(U32, Hp.Tg(m, c), 18, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; {==}), 2n+d),
        h4((%Equal.sym(U32, Hp.Tg(m, c), 18, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 4)) == False{} : Bool}; {==}), d))
    case 19n+p:
      {==}

def view.frame.fv_kid(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +k: Nat, +bit: U32,
  +etg: {Hp.Tg(m2, c) == Hp.Tg(m, c) : U32}, +efk: {Hp.Fd(k, m2, c) == Hp.Fd(k, m, c) : U32},
  hc: @+hz: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), bit)) == False{} : Bool} ->
    {Hp.Fd(0n, m2, Hp.Fd(k, m, c)) == Hp.Fd(0n, m, Hp.Fd(k, m, c)) : U32}) ->
  {Hp.V.fv.kid(m2, c, k, bit) == Hp.V.fv.kid(m, c, k, bit) : U32}:
  %Equal.sym(U32, Hp.Tg(m2, c), Hp.Tg(m, c), etg) :
    {Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(_), bit)), 0,
      Mc.Img.down(Hp.Fv(m2, Hp.Fd(k, m2, c)), U32.from_nat(Hs.Tbl.bind(_, k)))) == Hp.V.fv.kid(m, c, k, bit) : U32}
  %Equal.sym(U32, Hp.Fd(k, m2, c), Hp.Fd(k, m, c), efk) :
    {Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), bit)), 0,
      Mc.Img.down(Hp.Fv(m2, _), U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, c), k)))) == Hp.V.fv.kid(m, c, k, bit) : U32}
  K.bool.case(U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), bit)),
    {Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), bit)), 0,
      Mc.Img.down(Hp.Fv(m2, Hp.Fd(k, m, c)), U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, c), k)))) == Hp.V.fv.kid(m, c, k, bit) : U32},
    ht =>
      %Equal.sym(Bool, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), bit)), True{}, ht) :
        {Bool.pick(U32, _, 0, Mc.Img.down(Hp.Fv(m2, Hp.Fd(k, m, c)), U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, c), k)))) ==
          Bool.pick(U32, _, 0, Mc.Img.down(Hp.Fv(m, Hp.Fd(k, m, c)), U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, c), k)))) : U32}
      {==},
    hf =>
      %Equal.sym(Bool, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), bit)), False{}, hf) :
        {Bool.pick(U32, _, 0, Mc.Img.down(Hp.Fv(m2, Hp.Fd(k, m, c)), U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, c), k)))) ==
          Bool.pick(U32, _, 0, Mc.Img.down(Hp.Fv(m, Hp.Fd(k, m, c)), U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, c), k)))) : U32}
      Equal.cong(U32, U32, z => Mc.Img.down(U32.shrn(z, 13n), U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, c), k))),
        Hp.Fd(0n, m2, Hp.Fd(k, m, c)), Hp.Fd(0n, m, Hp.Fd(k, m, c)), hc(hf)))

def view.frame.all_static.opt(+b: U32, +v: U32, +r1: List<&2, U32>, +r2: List<&2, U32>,
  +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  hv: @+hz: {U32.is_zero(b) == False{} : Bool} -> {Hp.Fd(0n, m2, v) == Hp.Fd(0n, m, v) : U32},
  +hr: {Hp.V.all.static(r1, m2) == Hp.V.all.static(r2, m) : Bool}) ->
  {Hp.V.all.static(Hp.V.opt(b, v, r1), m2) == Hp.V.all.static(Hp.V.opt(b, v, r2), m) : Bool}:
  K.bool.case(U32.is_zero(b),
    {Hp.V.all.static(Hp.V.opt(b, v, r1), m2) == Hp.V.all.static(Hp.V.opt(b, v, r2), m) : Bool},
    ht =>
      %Equal.sym(Bool, U32.is_zero(b), True{}, ht) :
        {Hp.V.all.static(Bool.pick(List<&2, U32>, _, r1, Con{v, r1}), m2) ==
          Hp.V.all.static(Bool.pick(List<&2, U32>, _, r2, Con{v, r2}), m) : Bool}
      hr,
    hf =>
      %Equal.sym(Bool, U32.is_zero(b), False{}, hf) :
        {Hp.V.all.static(Bool.pick(List<&2, U32>, _, r1, Con{v, r1}), m2) ==
          Hp.V.all.static(Bool.pick(List<&2, U32>, _, r2, Con{v, r2}), m) : Bool}
      +est = Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.static()), 0), Hp.Fd(0n, m2, v), Hp.Fd(0n, m, v), hv(hf))
      %Equal.sym(Bool, Hp.Fl(m2, v, Mc.F.static()), Hp.Fl(m, v, Mc.F.static()), est) :
        {_ && Hp.V.all.static(r1, m2) == Hp.Fl(m, v, Mc.F.static()) && Hp.V.all.static(r2, m) : Bool}
      %Equal.sym(Bool, Hp.V.all.static(r1, m2), Hp.V.all.static(r2, m), hr) :
        {Hp.Fl(m, v, Mc.F.static()) && _ == Hp.Fl(m, v, Mc.F.static()) && Hp.V.all.static(r2, m) : Bool}
      {==})

def view.frame.chk(+x: Hp.Cx, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +e0: {Hp.Fd(0n, m2, c) == Hp.Fd(0n, m, c) : U32}, +e2: {Hp.Fd(2n, m2, c) == Hp.Fd(2n, m, c) : U32},
  +e3: {Hp.Fd(3n, m2, c) == Hp.Fd(3n, m, c) : U32}, +e4: {Hp.Fd(4n, m2, c) == Hp.Fd(4n, m, c) : U32},
  +hb: {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool},
  hc2: @+hz: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 1)) == False{} : Bool} ->
    {Hp.Fd(0n, m2, Hp.Fd(2n, m, c)) == Hp.Fd(0n, m, Hp.Fd(2n, m, c)) : U32},
  hc3: @+hz: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 2)) == False{} : Bool} ->
    {Hp.Fd(0n, m2, Hp.Fd(3n, m, c)) == Hp.Fd(0n, m, Hp.Fd(3n, m, c)) : U32},
  hc4: @+hz: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 4)) == False{} : Bool} ->
    {Hp.Fd(0n, m2, Hp.Fd(4n, m, c)) == Hp.Fd(0n, m, Hp.Fd(4n, m, c)) : U32},
  hc2b: @+hz: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 1)) == False{} : Bool} ->
    {Hp.Fd(0n, m2, Hp.Fd(2n, m, c)) == Hp.Fd(0n, m, Hp.Fd(2n, m, c)) : U32},
  hc3b: @+hz: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 2)) == False{} : Bool} ->
    {Hp.Fd(0n, m2, Hp.Fd(3n, m, c)) == Hp.Fd(0n, m, Hp.Fd(3n, m, c)) : U32},
  hc4b: @+hz: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 4)) == False{} : Bool} ->
    {Hp.Fd(0n, m2, Hp.Fd(4n, m, c)) == Hp.Fd(0n, m, Hp.Fd(4n, m, c)) : U32}) ->
  {Hp.V.chk(x, m2, c, d, t) == Hp.V.chk(x, m, c, d, t) : Bool}:
  +etg = Equal.cong(U32, U32, z => U32.and(z, 63), Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), e0)
  +efv = Equal.cong(U32, U32, z => U32.shrn(z, 13n), Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), e0)
  +eb2 = Equal.trans(Bool, Hp.Fl(m2, c, Mc.F.build()), Hp.Fl(m, c, Mc.F.build()), False{},
    Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.build()), 0), Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), e0), hb)
  +emk1 = view.mask.no_build(m, c, hb)
  +emk2 = Equal.trans(U32, Hp.V.mask(m2, c), Hs.Tbl.mask(Hp.Tg(m2, c)), Hs.Tbl.mask(Hp.Tg(m, c)),
    view.mask.no_build(m2, c, eb2), Equal.cong(U32, U32, z => Hs.Tbl.mask(z), Hp.Tg(m2, c), Hp.Tg(m, c), etg))
  +fk2 = view.frame.fv_kid(m, m2, c, 2n, 1, etg, e2, hc2)
  +fk3 = view.frame.fv_kid(m, m2, c, 3n, 2, etg, e3, hc3)
  +fk4 = view.frame.fv_kid(m, m2, c, 4n, 4, etg, e4, hc4)
  +efvk =
    {(%Equal.sym(U32, Hp.V.fv.kid(m2, c, 2n, 1), Hp.V.fv.kid(m, c, 2n, 1), fk2) :
      {U32.max(_, U32.max(Hp.V.fv.kid(m2, c, 3n, 2), Hp.V.fv.kid(m2, c, 4n, 4))) == Hp.V.fv.kids(m, c) : U32};
    (%Equal.sym(U32, Hp.V.fv.kid(m2, c, 3n, 2), Hp.V.fv.kid(m, c, 3n, 2), fk3) :
      {U32.max(Hp.V.fv.kid(m, c, 2n, 1), U32.max(_, Hp.V.fv.kid(m2, c, 4n, 4))) == Hp.V.fv.kids(m, c) : U32};
    (%Equal.sym(U32, Hp.V.fv.kid(m2, c, 4n, 4), Hp.V.fv.kid(m, c, 4n, 4), fk4) :
      {U32.max(Hp.V.fv.kid(m, c, 2n, 1), U32.max(Hp.V.fv.kid(m, c, 3n, 2), _)) == Hp.V.fv.kids(m, c) : U32};
    {==}))) : {Hp.V.fv.kids(m2, c) == Hp.V.fv.kids(m, c) : U32}}
  +efvo =
    {(%Equal.sym(U32, Hp.Tg(m2, c), Hp.Tg(m, c), etg) :
      {Bool.pick(Bool, U32.is_zero(_), U32.is_zero(Hp.Fv(m2, c)) || U32.is_eq(Hp.Fv(m2, c), Hp.V.fv.var(Hp.Fd(2n, m2, c))),
        U32.is_eq(Hp.Fv(m2, c), Hp.V.fv.kids(m2, c))) == Hp.V.fv.ok(m, c) : Bool};
    (%Equal.sym(U32, Hp.Fv(m2, c), Hp.Fv(m, c), efv) :
      {Bool.pick(Bool, U32.is_zero(Hp.Tg(m, c)), U32.is_zero(_) || U32.is_eq(_, Hp.V.fv.var(Hp.Fd(2n, m2, c))),
        U32.is_eq(_, Hp.V.fv.kids(m2, c))) == Hp.V.fv.ok(m, c) : Bool};
    (%Equal.sym(U32, Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c), e2) :
      {Bool.pick(Bool, U32.is_zero(Hp.Tg(m, c)), U32.is_zero(Hp.Fv(m, c)) || U32.is_eq(Hp.Fv(m, c), Hp.V.fv.var(_)),
        U32.is_eq(Hp.Fv(m, c), Hp.V.fv.kids(m2, c))) == Hp.V.fv.ok(m, c) : Bool};
    (%Equal.sym(U32, Hp.V.fv.kids(m2, c), Hp.V.fv.kids(m, c), efvk) :
      {Bool.pick(Bool, U32.is_zero(Hp.Tg(m, c)), U32.is_zero(Hp.Fv(m, c)) || U32.is_eq(Hp.Fv(m, c), Hp.V.fv.var(Hp.Fd(2n, m, c))),
        U32.is_eq(Hp.Fv(m, c), _)) == Hp.V.fv.ok(m, c) : Bool};
    {==})))) : {Hp.V.fv.ok(m2, c) == Hp.V.fv.ok(m, c) : Bool}}
  +tmk = Hs.Tbl.mask(Hp.Tg(m, c))
  +east =
    {(%Equal.sym(U32, Hp.V.mask(m2, c), tmk, emk2) :
      {Hp.V.all.static(Hp.V.opt(U32.and(_, 1), Hp.Fd(2n, m2, c), Hp.V.opt(U32.and(_, 2), Hp.Fd(3n, m2, c),
        Hp.V.opt(U32.and(_, 4), Hp.Fd(4n, m2, c), []))), m2) == Hp.V.all.static(Hp.Ptrs(m, c), m) : Bool};
    (%Equal.sym(U32, Hp.V.mask(m, c), tmk, emk1) :
      {Hp.V.all.static(Hp.V.opt(U32.and(tmk, 1), Hp.Fd(2n, m2, c), Hp.V.opt(U32.and(tmk, 2), Hp.Fd(3n, m2, c),
        Hp.V.opt(U32.and(tmk, 4), Hp.Fd(4n, m2, c), []))), m2) ==
        Hp.V.all.static(Hp.V.opt(U32.and(_, 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(_, 2), Hp.Fd(3n, m, c),
          Hp.V.opt(U32.and(_, 4), Hp.Fd(4n, m, c), []))), m) : Bool};
    (%Equal.sym(U32, Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c), e2) :
      {Hp.V.all.static(Hp.V.opt(U32.and(tmk, 1), _, Hp.V.opt(U32.and(tmk, 2), Hp.Fd(3n, m2, c),
        Hp.V.opt(U32.and(tmk, 4), Hp.Fd(4n, m2, c), []))), m2) ==
        Hp.V.all.static(Hp.V.opt(U32.and(tmk, 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(tmk, 2), Hp.Fd(3n, m, c),
          Hp.V.opt(U32.and(tmk, 4), Hp.Fd(4n, m, c), []))), m) : Bool};
    (%Equal.sym(U32, Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c), e3) :
      {Hp.V.all.static(Hp.V.opt(U32.and(tmk, 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(tmk, 2), _,
        Hp.V.opt(U32.and(tmk, 4), Hp.Fd(4n, m2, c), []))), m2) ==
        Hp.V.all.static(Hp.V.opt(U32.and(tmk, 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(tmk, 2), Hp.Fd(3n, m, c),
          Hp.V.opt(U32.and(tmk, 4), Hp.Fd(4n, m, c), []))), m) : Bool};
    (%Equal.sym(U32, Hp.Fd(4n, m2, c), Hp.Fd(4n, m, c), e4) :
      {Hp.V.all.static(Hp.V.opt(U32.and(tmk, 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(tmk, 2), Hp.Fd(3n, m, c),
        Hp.V.opt(U32.and(tmk, 4), _, []))), m2) ==
        Hp.V.all.static(Hp.V.opt(U32.and(tmk, 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(tmk, 2), Hp.Fd(3n, m, c),
          Hp.V.opt(U32.and(tmk, 4), Hp.Fd(4n, m, c), []))), m) : Bool};
    view.frame.all_static.opt(U32.and(tmk, 1), Hp.Fd(2n, m, c),
      Hp.V.opt(U32.and(tmk, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(tmk, 4), Hp.Fd(4n, m, c), [])),
      Hp.V.opt(U32.and(tmk, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(tmk, 4), Hp.Fd(4n, m, c), [])),
      m, m2, hc2b,
      view.frame.all_static.opt(U32.and(tmk, 2), Hp.Fd(3n, m, c),
        Hp.V.opt(U32.and(tmk, 4), Hp.Fd(4n, m, c), []), Hp.V.opt(U32.and(tmk, 4), Hp.Fd(4n, m, c), []),
        m, m2, hc3b,
        view.frame.all_static.opt(U32.and(tmk, 4), Hp.Fd(4n, m, c), [], [], m, m2, hc4b, {==})))))))) :
      {Hp.V.all.static(Hp.Ptrs(m2, c), m2) == Hp.V.all.static(Hp.Ptrs(m, c), m) : Bool}}
  +esto =
    {(%Equal.sym(U32, Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), e0) :
      {Bool.not(U32.is_ne(U32.and(_, Mc.F.static()), 0)) ||
        (Hp.V.all.static(Hp.Ptrs(m2, c), m2) && (Bool.not(U32.is_zero(U32.and(_, 63))) || Bool.not(U32.is_zero(U32.shrn(_, 13n))))) ==
        Hp.V.st.ok(m, c) : Bool};
    (%Equal.sym(Bool, Hp.V.all.static(Hp.Ptrs(m2, c), m2), Hp.V.all.static(Hp.Ptrs(m, c), m), east) :
      {Bool.not(Hp.Fl(m, c, Mc.F.static())) ||
        (_ && (Bool.not(U32.is_zero(Hp.Tg(m, c))) || Bool.not(U32.is_zero(Hp.Fv(m, c))))) == Hp.V.st.ok(m, c) : Bool};
    {==})) : {Hp.V.st.ok(m2, c) == Hp.V.st.ok(m, c) : Bool}}
  %Equal.sym(U32, Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), e0) :
    {Bool.not(U32.is_ne(U32.and(_, Mc.F.build()), 0)) && Hp.V.beq(U32.is_ne(U32.and(_, Mc.F.data()), 0), El.Term.is_data(t)) &&
      (Bool.not(U32.is_ne(U32.and(_, Mc.F.value()), 0)) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
      Hp.V.q.ok(U32.and(U32.shrn(_, 6n), 3), t) &&
      Hp.V.leaf.ok(x, U32.is_zero(U32.shrn(_, 13n)), Hp.Fd(2n, m2, c), d, t) &&
      Hp.V.fv.ok(m2, c) && Hp.V.st.ok(m2, c) == Hp.V.chk(x, m, c, d, t) : Bool}
  %Equal.sym(U32, Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c), e2) :
    {Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
      (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) && Hp.V.q.ok(Hp.Qn(m, c), t) &&
      Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), _, d, t) && Hp.V.fv.ok(m2, c) && Hp.V.st.ok(m2, c) == Hp.V.chk(x, m, c, d, t) : Bool}
  %Equal.sym(Bool, Hp.V.fv.ok(m2, c), Hp.V.fv.ok(m, c), efvo) :
    {Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
      (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) && Hp.V.q.ok(Hp.Qn(m, c), t) &&
      Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), d, t) && _ && Hp.V.st.ok(m2, c) == Hp.V.chk(x, m, c, d, t) : Bool}
  %Equal.sym(Bool, Hp.V.st.ok(m2, c), Hp.V.st.ok(m, c), esto) :
    {Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
      (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) && Hp.V.q.ok(Hp.Qn(m, c), t) &&
      Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), d, t) && Hp.V.fv.ok(m, c) && _ == Hp.V.chk(x, m, c, d, t) : Bool}
  {==}

def view.frame.zero_bit(-G: Type, +mk: U32, +bit: U32, +hm: {mk == 0 : U32},
  +hz: {U32.is_zero(U32.and(mk, bit)) == False{} : Bool}) -> G:
  +e2 = Equal.cong(U32, Bool, z => U32.is_zero(z), U32.and(0, bit), 0, Hs.mask.zero_and(bit))
  K.bool.tf2(G, U32.is_zero(U32.and(0, bit)), e2,
    (%hm : {U32.is_zero(U32.and(_, bit)) == False{} : Bool}; hz))

def view.frame.child_f0(+f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +d: Nat, +k: Nat, +bit: U32, +t: Bk.Term,
  +eb: {Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
    e2 => Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), e2), e3 => Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), e3),
    e4 => Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), e4)) == Some{t} : Maybe<&2, Bk.Term>},
  +hz: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), bit)) == False{} : Bool},
  +ha: {Hp.Agree(Hp.V.cells(f, m, Hp.Fd(k, m, c)), m, m2) == True{} : Bool}) ->
  {Hp.Fd(0n, m2, Hp.Fd(k, m, c)) == Hp.Fd(0n, m, Hp.Fd(k, m, c)) : U32}:
  match f:
    case 0n:
      view.frame.zero_bit({Hp.Fd(0n, m2, Hp.Fd(k, m, c)) == Hp.Fd(0n, m, Hp.Fd(k, m, c)) : U32},
        Hs.Tbl.mask(Hp.Tg(m, c)), bit,
        view.build.zero_mask(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)), t, {==}, eb), hz)
    case 1n+fp:
      +mkc = Hp.V.mask(m, Hp.Fd(k, m, c))
      +rc = Hp.V.app(U32.and(mkc, 1), Hp.V.cells(fp, m, Hp.Fd(2n, m, Hp.Fd(k, m, c))),
        Hp.V.app(U32.and(mkc, 2), Hp.V.cells(fp, m, Hp.Fd(3n, m, Hp.Fd(k, m, c))),
        Hp.V.app(U32.and(mkc, 4), Hp.V.cells(fp, m, Hp.Fd(4n, m, Hp.Fd(k, m, c))), [])))
      agree.same.f0(m, m2, Hp.Fd(k, m, c), K.bool.and_l(Hp.V.same(m, m2, Hp.Fd(k, m, c)), Hp.Agree(rc, m, m2), ha))

def view.frame.keep(zero: Bool, r: Maybe<&2, Bk.Term>, +f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +d: Nat,
  +e0: {Hp.Fd(0n, m2, c) == Hp.Fd(0n, m, c) : U32}, +e2: {Hp.Fd(2n, m2, c) == Hp.Fd(2n, m, c) : U32},
  +e3: {Hp.Fd(3n, m2, c) == Hp.Fd(3n, m, c) : U32}, +e4: {Hp.Fd(4n, m2, c) == Hp.Fd(4n, m, c) : U32},
  +hb: {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool},
  +er: {Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
    e2 => Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), e2), e3 => Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), e3),
    e4 => Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), e4)) == r : Maybe<&2, Bk.Term>},
  +ar: {Hp.Agree(Hp.V.app(U32.and(Hp.V.mask(m, c), 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
    Hp.V.app(U32.and(Hp.V.mask(m, c), 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
    Hp.V.app(U32.and(Hp.V.mask(m, c), 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []))), m, m2) == True{} : Bool}) ->
  {Hp.V.keep(zero, r, x, m2, c, d) == Hp.V.keep(zero, r, x, m, c, d) : Maybe<&2, Bk.Term>}:
  match zero r:
    case False{} Some{+t}:
      +mk = Hp.V.mask(m, c)
      +emk = view.mask.no_build(m, c, hb)
      +ar2 = agree.app.r(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
        Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])), m, m2, ar)
      +ar3 = agree.app.r(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
        Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []), m, m2, ar2)
      Equal.cong(Bool, Maybe<&2, Bk.Term>, b => Bool.pick(Maybe<&2, Bk.Term>, b, Some{t}, None{}),
        Hp.V.chk(x, m2, c, d, t), Hp.V.chk(x, m, c, d, t),
        view.frame.chk(x, m, m2, c, d, t, e0, e2, e3, e4, hb,
          hz => view.frame.child_f0(f, x, m, m2, c, d, 2n, 1, t, er, hz,
            agree.app.l(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
              Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])), m, m2,
              (%Equal.sym(U32, mk, Hs.Tbl.mask(Hp.Tg(m, c)), emk) : {U32.is_zero(U32.and(_, 1)) == False{} : Bool}; hz), ar)),
          hz => view.frame.child_f0(f, x, m, m2, c, d, 3n, 2, t, er, hz,
            agree.app.l(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
              Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []), m, m2,
              (%Equal.sym(U32, mk, Hs.Tbl.mask(Hp.Tg(m, c)), emk) : {U32.is_zero(U32.and(_, 2)) == False{} : Bool}; hz), ar2)),
          hz => view.frame.child_f0(f, x, m, m2, c, d, 4n, 4, t, er, hz,
            agree.app.l(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [], m, m2,
              (%Equal.sym(U32, mk, Hs.Tbl.mask(Hp.Tg(m, c)), emk) : {U32.is_zero(U32.and(_, 4)) == False{} : Bool}; hz), ar3)),
          hz => view.frame.child_f0(f, x, m, m2, c, d, 2n, 1, t, er, hz,
            agree.app.l(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
              Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])), m, m2,
              (%Equal.sym(U32, mk, Hs.Tbl.mask(Hp.Tg(m, c)), emk) : {U32.is_zero(U32.and(_, 1)) == False{} : Bool}; hz), ar)),
          hz => view.frame.child_f0(f, x, m, m2, c, d, 3n, 2, t, er, hz,
            agree.app.l(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
              Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []), m, m2,
              (%Equal.sym(U32, mk, Hs.Tbl.mask(Hp.Tg(m, c)), emk) : {U32.is_zero(U32.and(_, 2)) == False{} : Bool}; hz), ar2)),
          hz => view.frame.child_f0(f, x, m, m2, c, d, 4n, 4, t, er, hz,
            agree.app.l(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [], m, m2,
              (%Equal.sym(U32, mk, Hs.Tbl.mask(Hp.Tg(m, c)), emk) : {U32.is_zero(U32.and(_, 4)) == False{} : Bool}; hz), ar3))))
    case False{} None{}:
      {==}
    case True{} _:
      {==}

def Hp.view.frame(g, x, m, m2, c, d, a):
  match g:
    case 0n:
      {==}
    case 1n+f:
      +mk = Hp.V.mask(m, c)
      +rest = Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
        Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
        Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])))
      +hs = K.bool.and_l(Hp.V.same(m, m2, c), Hp.Agree(rest, m, m2), a)
      +ar = K.bool.and_r(Hp.V.same(m, m2, c), Hp.Agree(rest, m, m2), a)
      +e0 = agree.same.f0(m, m2, c, hs)
      +e2 = agree.same.f2(m, m2, c, hs)
      +e3 = agree.same.f3(m, m2, c, hs)
      +e4 = agree.same.f4(m, m2, c, hs)
      K.bool.case(Hp.Fl(m, c, Mc.F.build()), {Hp.V.tm(1n+f, x, m2, c, d) == Hp.V.tm(1n+f, x, m, c, d) : Maybe<&2, Bk.Term>},
        hbt =>
          +hbt2 = Equal.trans(Bool, Hp.Fl(m2, c, Mc.F.build()), Hp.Fl(m, c, Mc.F.build()), True{},
            Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.build()), 0), Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), e0), hbt)
          Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(1n+f, x, m2, c, d), None{}, Hp.V.tm(1n+f, x, m, c, d),
            view.keep.build_true(U32.is_zero(c),
              Hp.V.build(U32.to_nat(Hp.Tg(m2, c)), x, m2, c, d, Hp.V.quan(Hp.Qn(m2, c)),
                ec => Hp.V.tm(f, x, m2, Hp.Fd(2n, m2, c), ec),
                ec => Hp.V.tm(f, x, m2, Hp.Fd(3n, m2, c), ec),
                ec => Hp.V.tm(f, x, m2, Hp.Fd(4n, m2, c), ec)), x, m2, c, d, hbt2),
            Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(1n+f, x, m, c, d), None{},
              view.keep.build_true(U32.is_zero(c),
                Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
                  ec => Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), ec),
                  ec => Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), ec),
                  ec => Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), ec)), x, m, c, d, hbt))),
        hbf =>
          +etg = Equal.cong(U32, U32, z => U32.and(z, 63), Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), e0)
          +eqn = Equal.cong(U32, U32, z => U32.and(U32.shrn(z, 6n), 3), Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), e0)
          +efv = Equal.cong(U32, U32, z => U32.shrn(z, 13n), Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), e0)
          +emk = view.mask.no_build(m, c, hbf)
          +ar2 = agree.app.r(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
            Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])), m, m2, ar)
          +ar3 = agree.app.r(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
            Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []), m, m2, ar2)
          +rb1 = Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
            ec => Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), ec),
            ec => Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), ec),
            ec => Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), ec))
          +rb2b = Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m2, c, d, Hp.V.quan(Hp.Qn(m, c)),
            ec => Hp.V.tm(f, x, m2, Hp.Fd(2n, m, c), ec),
            ec => Hp.V.tm(f, x, m2, Hp.Fd(3n, m, c), ec),
            ec => Hp.V.tm(f, x, m2, Hp.Fd(4n, m, c), ec))
          +erbb = view.frame.build(U32.to_nat(Hp.Tg(m, c)), x, m, m2, c, d, Hp.V.quan(Hp.Qn(m, c)),
            ec => Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), ec),
            ec => Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), ec),
            ec => Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), ec),
            ec => Hp.V.tm(f, x, m2, Hp.Fd(2n, m, c), ec),
            ec => Hp.V.tm(f, x, m2, Hp.Fd(3n, m, c), ec),
            ec => Hp.V.tm(f, x, m2, Hp.Fd(4n, m, c), ec),
            {==}, efv, e2,
            hz => ec => Hp.view.frame(f, x, m, m2, Hp.Fd(2n, m, c), ec,
              agree.app.l(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
                Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])), m, m2,
                (%Equal.sym(U32, mk, Hs.Tbl.mask(Hp.Tg(m, c)), emk) : {U32.is_zero(U32.and(_, 1)) == False{} : Bool}; hz), ar)),
            hz => ec => Hp.view.frame(f, x, m, m2, Hp.Fd(3n, m, c), ec,
              agree.app.l(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
                Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []), m, m2,
                (%Equal.sym(U32, mk, Hs.Tbl.mask(Hp.Tg(m, c)), emk) : {U32.is_zero(U32.and(_, 2)) == False{} : Bool}; hz), ar2)),
            hz => ec => Hp.view.frame(f, x, m, m2, Hp.Fd(4n, m, c), ec,
              agree.app.l(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [], m, m2,
                (%Equal.sym(U32, mk, Hs.Tbl.mask(Hp.Tg(m, c)), emk) : {U32.is_zero(U32.and(_, 4)) == False{} : Bool}; hz), ar3)))
          %Equal.sym(U32, Hp.Tg(m2, c), Hp.Tg(m, c), etg) :
            {Hp.V.keep(U32.is_zero(c), Hp.V.build(U32.to_nat(_), x, m2, c, d, Hp.V.quan(Hp.Qn(m2, c)),
              ec => Hp.V.tm(f, x, m2, Hp.Fd(2n, m2, c), ec),
              ec => Hp.V.tm(f, x, m2, Hp.Fd(3n, m2, c), ec),
              ec => Hp.V.tm(f, x, m2, Hp.Fd(4n, m2, c), ec)), x, m2, c, d) == Hp.V.tm(1n+f, x, m, c, d) : Maybe<&2, Bk.Term>}
          %Equal.sym(U32, Hp.Qn(m2, c), Hp.Qn(m, c), eqn) :
            {Hp.V.keep(U32.is_zero(c), Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m2, c, d, Hp.V.quan(_),
              ec => Hp.V.tm(f, x, m2, Hp.Fd(2n, m2, c), ec),
              ec => Hp.V.tm(f, x, m2, Hp.Fd(3n, m2, c), ec),
              ec => Hp.V.tm(f, x, m2, Hp.Fd(4n, m2, c), ec)), x, m2, c, d) == Hp.V.tm(1n+f, x, m, c, d) : Maybe<&2, Bk.Term>}
          %Equal.sym(U32, Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c), e2) :
            {Hp.V.keep(U32.is_zero(c), Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m2, c, d, Hp.V.quan(Hp.Qn(m, c)),
              ec => Hp.V.tm(f, x, m2, _, ec),
              ec => Hp.V.tm(f, x, m2, Hp.Fd(3n, m2, c), ec),
              ec => Hp.V.tm(f, x, m2, Hp.Fd(4n, m2, c), ec)), x, m2, c, d) == Hp.V.tm(1n+f, x, m, c, d) : Maybe<&2, Bk.Term>}
          %Equal.sym(U32, Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c), e3) :
            {Hp.V.keep(U32.is_zero(c), Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m2, c, d, Hp.V.quan(Hp.Qn(m, c)),
              ec => Hp.V.tm(f, x, m2, Hp.Fd(2n, m, c), ec),
              ec => Hp.V.tm(f, x, m2, _, ec),
              ec => Hp.V.tm(f, x, m2, Hp.Fd(4n, m2, c), ec)), x, m2, c, d) == Hp.V.tm(1n+f, x, m, c, d) : Maybe<&2, Bk.Term>}
          %Equal.sym(U32, Hp.Fd(4n, m2, c), Hp.Fd(4n, m, c), e4) :
            {Hp.V.keep(U32.is_zero(c), Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m2, c, d, Hp.V.quan(Hp.Qn(m, c)),
              ec => Hp.V.tm(f, x, m2, Hp.Fd(2n, m, c), ec),
              ec => Hp.V.tm(f, x, m2, Hp.Fd(3n, m, c), ec),
              ec => Hp.V.tm(f, x, m2, _, ec)), x, m2, c, d) == Hp.V.tm(1n+f, x, m, c, d) : Maybe<&2, Bk.Term>}
          %Equal.sym(Maybe<&2, Bk.Term>, rb2b, rb1, erbb) :
            {Hp.V.keep(U32.is_zero(c), _, x, m2, c, d) == Hp.V.keep(U32.is_zero(c), rb1, x, m, c, d) : Maybe<&2, Bk.Term>}
          view.frame.keep(U32.is_zero(c), rb1, f, x, m, m2, c, d, e0, e2, e3, e4, hbf, {==}, ar))

# view.static helpers and law
# ---------------------------

def view.all_static.opt_h(+b: U32, +v: U32, +rest: List<&2, U32>, +m: Cr.Cir.Cells,
  +hz: {U32.is_zero(b) == False{} : Bool}, +h: {Hp.V.all.static(Hp.V.opt(b, v, rest), m) == True{} : Bool}) ->
  {Hp.Fl(m, v, Mc.F.static()) == True{} : Bool}:
  K.bool.and_l(Hp.Fl(m, v, Mc.F.static()), Hp.V.all.static(rest, m),
    (%hz : {Hp.V.all.static(Bool.pick(List<&2, U32>, _, rest, Con{v, rest}), m) == True{} : Bool}; h))

def view.all_static.opt_t(+b: U32, +v: U32, +rest: List<&2, U32>, +m: Cr.Cir.Cells,
  +h: {Hp.V.all.static(Hp.V.opt(b, v, rest), m) == True{} : Bool}) -> {Hp.V.all.static(rest, m) == True{} : Bool}:
  K.bool.case(U32.is_zero(b), {Hp.V.all.static(rest, m) == True{} : Bool},
    ht => (%ht : {Hp.V.all.static(Bool.pick(List<&2, U32>, _, rest, Con{v, rest}), m) == True{} : Bool}; h),
    hf => K.bool.and_r(Hp.Fl(m, v, Mc.F.static()), Hp.V.all.static(rest, m),
      (%hf : {Hp.V.all.static(Bool.pick(List<&2, U32>, _, rest, Con{v, rest}), m) == True{} : Bool}; h)))

def view.st.all(+m: Cr.Cir.Cells, +c: U32, +hs: {Hp.Fl(m, c, Mc.F.static()) == True{} : Bool},
  +hst: {Hp.V.st.ok(m, c) == True{} : Bool}) -> {Hp.V.all.static(Hp.Ptrs(m, c), m) == True{} : Bool}:
  K.bool.and_l(Hp.V.all.static(Hp.Ptrs(m, c), m), Bool.not(U32.is_zero(Hp.Tg(m, c))) || Bool.not(U32.is_zero(Hp.Fv(m, c))),
    (%hs : {Bool.not(_) || (Hp.V.all.static(Hp.Ptrs(m, c), m) &&
      (Bool.not(U32.is_zero(Hp.Tg(m, c))) || Bool.not(U32.is_zero(Hp.Fv(m, c))))) == True{} : Bool}; hst))

def view.st.no_poison(+m: Cr.Cir.Cells, +c: U32, +hs: {Hp.Fl(m, c, Mc.F.static()) == True{} : Bool},
  +hst: {Hp.V.st.ok(m, c) == True{} : Bool}, +htg: {Hp.Tg(m, c) == 0 : U32}) -> {U32.is_zero(Hp.Fv(m, c)) == False{} : Bool}:
  +h3 = K.bool.and_r(Hp.V.all.static(Hp.Ptrs(m, c), m), Bool.not(U32.is_zero(Hp.Tg(m, c))) || Bool.not(U32.is_zero(Hp.Fv(m, c))),
    (%hs : {Bool.not(_) || (Hp.V.all.static(Hp.Ptrs(m, c), m) &&
      (Bool.not(U32.is_zero(Hp.Tg(m, c))) || Bool.not(U32.is_zero(Hp.Fv(m, c))))) == True{} : Bool}; hst))
  K.bool.not_t(U32.is_zero(Hp.Fv(m, c)), (%htg : {Bool.not(U32.is_zero(_)) || Bool.not(U32.is_zero(Hp.Fv(m, c))) == True{} : Bool}; h3))

def view.leaf.not_var(+x: Hp.Cx, +z: Bool, +n: U32, +d: Nat, +e: Nat, t: Bk.Term,
  +hn: {U32.is_eq(Hp.V.tag(t), 0) == False{} : Bool}) ->
  {Hp.V.leaf.ok(x, z, n, e, t) == Hp.V.leaf.ok(x, z, n, d, t) : Bool}:
  match t:
    case Bk.Term.Var{i}:
      K.bool.tf({Hp.V.leaf.ok(x, z, n, e, Bk.Term.Var{i}) == Hp.V.leaf.ok(x, z, n, d, Bk.Term.Var{i}) : Bool}, hn)
    case Bk.Term.Ref{k}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{k}:
      {==}
    case Bk.Term.Mat{k, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def view.leaf.not_poison(+x: Hp.Cx, +n: U32, +d: Nat, +e: Nat, t: Bk.Term) ->
  {Hp.V.leaf.ok(x, False{}, n, e, t) == Hp.V.leaf.ok(x, False{}, n, d, t) : Bool}:
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def view.static.build(tag: Nat, +f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +e: Nat, +q: Bk.Quan, +t: Bk.Term,
  +et: {U32.to_nat(Hp.Tg(m, c)) == tag : Nat},
  +hs: {Hp.Fl(m, c, Mc.F.static()) == True{} : Bool},
  +hst: {Hp.V.st.ok(m, c) == True{} : Bool},
  h2: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 1)) == False{} : Bool} -> @a: Nat -> @b: Nat -> @u: Bk.Term ->
    {Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), a) == Some{u} : Maybe<&2, Bk.Term>} -> {Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), b) == Some{u} : Maybe<&2, Bk.Term>},
  h3: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 2)) == False{} : Bool} -> @a: Nat -> @b: Nat -> @u: Bk.Term ->
    {Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), a) == Some{u} : Maybe<&2, Bk.Term>} -> {Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), b) == Some{u} : Maybe<&2, Bk.Term>},
  h4: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 4)) == False{} : Bool} -> @a: Nat -> @b: Nat -> @u: Bk.Term ->
    {Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), a) == Some{u} : Maybe<&2, Bk.Term>} -> {Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), b) == Some{u} : Maybe<&2, Bk.Term>},
  +eb: {Hp.V.build(tag, x, m, c, d, q, e2 => Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), e2),
    e3 => Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), e3), e4 => Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), e4)) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.build(tag, x, m, c, e, q, e2 => Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), e2),
    e3 => Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), e3), e4 => Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), e4)) == Some{t} : Maybe<&2, Bk.Term>}:
  match tag:
    case 0n:
      +hnz = view.st.no_poison(m, c, hs, hst, view.u32.to_nat_inj(Hp.Tg(m, c), 0, et))
      %Equal.sym(Bool, U32.is_zero(Hp.Fv(m, c)), False{}, hnz) :
        {Some{Bk.Term.Var{Bool.pick(Nat, _, e, U32.to_nat(Hp.Fd(2n, m, c)))}} == Some{t} : Maybe<&2, Bk.Term>}
      (%hnz : {Some{Bk.Term.Var{Bool.pick(Nat, _, d, U32.to_nat(Hp.Fd(2n, m, c)))}} == Some{t} : Maybe<&2, Bk.Term>}; eb)
    case 1n:
      eb
    case 2n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 2, et)
      view.mk2.mono(a => b => Bk.Term.Ann{a, b}, Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), d),
        Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), e), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), e), t,
        h2((%Equal.sym(U32, Hp.Tg(m, c), 2, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==}), d, e),
        h3((%Equal.sym(U32, Hp.Tg(m, c), 2, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; {==}), d, e), eb)
    case 3n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 3, et)
      view.mk2.mono(a => b => Bk.Term.Let{q, a, b}, Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), 1n+d),
        Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), e), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), 1n+e), t,
        h2((%Equal.sym(U32, Hp.Tg(m, c), 3, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==}), d, e),
        h3((%Equal.sym(U32, Hp.Tg(m, c), 3, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; {==}), 1n+d, 1n+e), eb)
    case 4n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 4, et)
      view.mk1.mono(a => Bk.Term.Typ{a}, Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), e), t,
        h2((%Equal.sym(U32, Hp.Tg(m, c), 4, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==}), d, e), eb)
    case 5n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 5, et)
      view.mk2.mono(a => b => Bk.Term.Min{a, b}, Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), d),
        Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), e), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), e), t,
        h2((%Equal.sym(U32, Hp.Tg(m, c), 5, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==}), d, e),
        h3((%Equal.sym(U32, Hp.Tg(m, c), 5, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; {==}), d, e), eb)
    case 6n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 6, et)
      view.mk2.mono(a => b => Bk.Term.All{q, a, b}, Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), 1n+d),
        Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), e), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), 1n+e), t,
        h2((%Equal.sym(U32, Hp.Tg(m, c), 6, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==}), d, e),
        h3((%Equal.sym(U32, Hp.Tg(m, c), 6, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; {==}), 1n+d, 1n+e), eb)
    case 7n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 7, et)
      view.mk1.mono(a => Bk.Term.Lam{q, a}, Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), 1n+d), Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), 1n+e), t,
        h2((%Equal.sym(U32, Hp.Tg(m, c), 7, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==}), 1n+d, 1n+e), eb)
    case 8n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 8, et)
      view.mk2.mono(a => b => Bk.Term.App{q, a, b}, Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), d),
        Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), e), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), e), t,
        h2((%Equal.sym(U32, Hp.Tg(m, c), 8, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==}), d, e),
        h3((%Equal.sym(U32, Hp.Tg(m, c), 8, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; {==}), d, e), eb)
    case 9n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 9, et)
      view.mk2.mono(a => b => Bk.Term.Sig{q, a, b}, Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), 1n+d),
        Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), e), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), 1n+e), t,
        h2((%Equal.sym(U32, Hp.Tg(m, c), 9, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==}), d, e),
        h3((%Equal.sym(U32, Hp.Tg(m, c), 9, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; {==}), 1n+d, 1n+e), eb)
    case 10n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 10, et)
      view.mk2.mono(a => b => Bk.Term.Tup{q, a, b}, Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), d),
        Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), e), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), e), t,
        h2((%Equal.sym(U32, Hp.Tg(m, c), 10, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==}), d, e),
        h3((%Equal.sym(U32, Hp.Tg(m, c), 10, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; {==}), d, e), eb)
    case 11n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 11, et)
      view.mk1.mono(a => Bk.Term.Prj{a}, Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), e), t,
        h2((%Equal.sym(U32, Hp.Tg(m, c), 11, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==}), d, e), eb)
    case 12n:
      eb
    case 13n:
      eb
    case 14n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 14, et)
      view.mat.mono(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), d), Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), d),
        Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), e), Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), e), t,
        h3((%Equal.sym(U32, Hp.Tg(m, c), 14, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; {==}), d, e),
        h4((%Equal.sym(U32, Hp.Tg(m, c), 14, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 4)) == False{} : Bool}; {==}), d, e), eb)
    case 15n:
      eb
    case 16n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 16, et)
      view.mk3.mono(a => b => u => Bk.Term.Eql{a, b, u},
        Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), d), Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), d),
        Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), e), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), e), Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), e), t,
        h2((%Equal.sym(U32, Hp.Tg(m, c), 16, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==}), d, e),
        h3((%Equal.sym(U32, Hp.Tg(m, c), 16, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; {==}), d, e),
        h4((%Equal.sym(U32, Hp.Tg(m, c), 16, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 4)) == False{} : Bool}; {==}), d, e), eb)
    case 17n:
      eb
    case 18n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 18, et)
      view.mk3.mono(a => b => u => Bk.Term.Rwt{a, b, u},
        Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), 2n+d), Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), d),
        Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), e), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), 2n+e), Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), e), t,
        h2((%Equal.sym(U32, Hp.Tg(m, c), 18, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==}), d, e),
        h3((%Equal.sym(U32, Hp.Tg(m, c), 18, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; {==}), 2n+d, 2n+e),
        h4((%Equal.sym(U32, Hp.Tg(m, c), 18, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 4)) == False{} : Bool}; {==}), d, e), eb)
    case 19n+p:
      eb

def Hp.view.static(g, x, m, c, d, e, t, hs, r):
  match g:
    case 0n:
      view.maybe.absurd(Bk.Term, {Hp.V.tm(0n, x, m, c, e) == Some{t} : Maybe<&2, Bk.Term>}, t, r)
    case 1n+f:
      +rb = Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
        a => Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), a),
        a => Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), a),
        a => Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), a))
      +hz = view.keep.zero(U32.is_zero(c), rb, x, m, c, d, t, r)
      +eb = view.keep.build(U32.is_zero(c), rb, x, m, c, d, t, r)
      +hc = view.keep.chk(U32.is_zero(c), rb, x, m, c, d, t, r)
      +hst = view.chk.st(x, m, c, d, t, hc)
      +emk = view.mask.no_build(m, c, view.chk.build_f(x, m, c, d, t, hc))
      +mk = Hp.V.mask(m, c)
      +hall = view.st.all(m, c, hs, hst)
      +hall2 = view.all_static.opt_t(U32.and(mk, 1), Hp.Fd(2n, m, c),
        Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(mk, 4), Hp.Fd(4n, m, c), [])), m, hall)
      +hall3 = view.all_static.opt_t(U32.and(mk, 2), Hp.Fd(3n, m, c),
        Hp.V.opt(U32.and(mk, 4), Hp.Fd(4n, m, c), []), m, hall2)
      +esb = view.static.build(U32.to_nat(Hp.Tg(m, c)), f, x, m, c, d, e, Hp.V.quan(Hp.Qn(m, c)), t, {==}, hs, hst,
        h1 => a => b => u => er => Hp.view.static(f, x, m, Hp.Fd(2n, m, c), a, b, u,
          view.all_static.opt_h(U32.and(mk, 1), Hp.Fd(2n, m, c),
            Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(mk, 4), Hp.Fd(4n, m, c), [])), m,
            (%Equal.sym(U32, mk, Hs.Tbl.mask(Hp.Tg(m, c)), emk) : {U32.is_zero(U32.and(_, 1)) == False{} : Bool}; h1), hall), er),
        h1 => a => b => u => er => Hp.view.static(f, x, m, Hp.Fd(3n, m, c), a, b, u,
          view.all_static.opt_h(U32.and(mk, 2), Hp.Fd(3n, m, c),
            Hp.V.opt(U32.and(mk, 4), Hp.Fd(4n, m, c), []), m,
            (%Equal.sym(U32, mk, Hs.Tbl.mask(Hp.Tg(m, c)), emk) : {U32.is_zero(U32.and(_, 2)) == False{} : Bool}; h1), hall2), er),
        h1 => a => b => u => er => Hp.view.static(f, x, m, Hp.Fd(4n, m, c), a, b, u,
          view.all_static.opt_h(U32.and(mk, 4), Hp.Fd(4n, m, c), [], m,
            (%Equal.sym(U32, mk, Hs.Tbl.mask(Hp.Tg(m, c)), emk) : {U32.is_zero(U32.and(_, 4)) == False{} : Bool}; h1), hall3), er), eb)
      +hl0 = K.bool.and_r(
        Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
          (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) && Hp.V.q.ok(Hp.Qn(m, c), t),
        Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), d, t), view.chk.c12345(x, m, c, d, t, hc))
      +hle = K.bool.case(U32.is_eq(Hp.V.tag(t), 0),
        {Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), e, t) == True{} : Bool},
        ht0 =>
          +htg0 = Equal.trans(U32, Hp.Tg(m, c), Hp.V.tag(t), 0, Hp.view.tag(1n+f, x, m, c, d, t, r), agree.u32.cmp.eq(Hp.V.tag(t), 0, ht0))
          +hnz = view.st.no_poison(m, c, hs, hst, htg0)
          %Equal.sym(Bool, U32.is_zero(Hp.Fv(m, c)), False{}, hnz) : {Hp.V.leaf.ok(x, _, Hp.Fd(2n, m, c), e, t) == True{} : Bool}
          %Equal.sym(Bool, Hp.V.leaf.ok(x, False{}, Hp.Fd(2n, m, c), e, t), Hp.V.leaf.ok(x, False{}, Hp.Fd(2n, m, c), d, t),
            view.leaf.not_poison(x, Hp.Fd(2n, m, c), d, e, t)) : {_ == True{} : Bool}
          (%hnz : {Hp.V.leaf.ok(x, _, Hp.Fd(2n, m, c), d, t) == True{} : Bool}; hl0),
        hf0 =>
          %Equal.sym(Bool, Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), e, t),
            Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), d, t),
            view.leaf.not_var(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), d, e, t, hf0)) : {_ == True{} : Bool}
          hl0)
      view.keep.of(U32.is_zero(c),
        Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, e, Hp.V.quan(Hp.Qn(m, c)),
          a => Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), a),
          a => Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), a),
          a => Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), a)),
        x, m, c, e, t, hz, esb, view.chk.map(x, m, c, d, e, t, t, hc, {==}, {==}, {==}, hle))

# view.deeper helpers and law
# ---------------------------

def view.nat.not_lt_add_r(i: Nat, d: Nat, +k: Nat, +h: {Nat.is_lt(i, d) == False{} : Bool}) ->
  {Nat.is_lt(Nat.add(i, k), d) == False{} : Bool}:
  match i d:
    case 0n 0n:
      match k:
        case 0n:
          {==}
        case 1n+r:
          {==}
    case 0n 1n+q:
      K.bool.tf({Nat.is_lt(k, 1n+q) == False{} : Bool}, h)
    case 1n+p 0n:
      {==}
    case 1n+p 1n+q:
      view.nat.not_lt_add_r(p, q, k, h)

def view.canon_shift(t: Bk.Term, +k: Nat, +d: Nat) ->
  {C.Canon.term(El.Term.shift(t, k, d), d) == C.Canon.term(t, d) : Bk.Term}:
  match t:
    case Bk.Term.Var{+i}:
      K.bool.case(Nat.is_lt(i, d),
        {Bk.Term.Var{C.Canon.var(Nat.is_lt(El.Term.shift.at(Nat.is_lt(i, d), i, k), d), El.Term.shift.at(Nat.is_lt(i, d), i, k), d)} ==
          Bk.Term.Var{C.Canon.var(Nat.is_lt(i, d), i, d)} : Bk.Term},
        ht =>
          %Equal.sym(Bool, Nat.is_lt(i, d), True{}, ht) :
            {Bk.Term.Var{C.Canon.var(Nat.is_lt(El.Term.shift.at(_, i, k), d), El.Term.shift.at(_, i, k), d)} ==
              Bk.Term.Var{C.Canon.var(_, i, d)} : Bk.Term}
          %Equal.sym(Bool, Nat.is_lt(i, d), True{}, ht) :
            {Bk.Term.Var{C.Canon.var(_, i, d)} == Bk.Term.Var{i} : Bk.Term}
          {==},
        hf =>
          %Equal.sym(Bool, Nat.is_lt(i, d), False{}, hf) :
            {Bk.Term.Var{C.Canon.var(Nat.is_lt(El.Term.shift.at(_, i, k), d), El.Term.shift.at(_, i, k), d)} ==
              Bk.Term.Var{C.Canon.var(_, i, d)} : Bk.Term}
          %Equal.sym(Bool, Nat.is_lt(Nat.add(i, k), d), False{}, view.nat.not_lt_add_r(i, d, k, hf)) :
            {Bk.Term.Var{C.Canon.var(_, Nat.add(i, k), d)} == Bk.Term.Var{d} : Bk.Term}
          {==})
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{+x, +T}:
      %Equal.sym(Bk.Term, C.Canon.term(El.Term.shift(x, k, d), d), C.Canon.term(x, d), view.canon_shift(x, k, d)) :
        {Bk.Term.Ann{_, C.Canon.term(El.Term.shift(T, k, d), d)} == Bk.Term.Ann{C.Canon.term(x, d), C.Canon.term(T, d)} : Bk.Term}
      %Equal.sym(Bk.Term, C.Canon.term(El.Term.shift(T, k, d), d), C.Canon.term(T, d), view.canon_shift(T, k, d)) :
        {Bk.Term.Ann{C.Canon.term(x, d), _} == Bk.Term.Ann{C.Canon.term(x, d), C.Canon.term(T, d)} : Bk.Term}
      {==}
    case Bk.Term.Let{q, +v, +f}:
      %Equal.sym(Bk.Term, C.Canon.term(El.Term.shift(v, k, d), d), C.Canon.term(v, d), view.canon_shift(v, k, d)) :
        {Bk.Term.Let{q, _, C.Canon.term(El.Term.shift(f, k, 1n+d), 1n+d)} == Bk.Term.Let{q, C.Canon.term(v, d), C.Canon.term(f, 1n+d)} : Bk.Term}
      %Equal.sym(Bk.Term, C.Canon.term(El.Term.shift(f, k, 1n+d), 1n+d), C.Canon.term(f, 1n+d), view.canon_shift(f, k, 1n+d)) :
        {Bk.Term.Let{q, C.Canon.term(v, d), _} == Bk.Term.Let{q, C.Canon.term(v, d), C.Canon.term(f, 1n+d)} : Bk.Term}
      {==}
    case Bk.Term.Typ{+q}:
      Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.Typ{z}, C.Canon.term(El.Term.shift(q, k, d), d), C.Canon.term(q, d), view.canon_shift(q, k, d))
    case Bk.Term.Min{+a, +b}:
      %Equal.sym(Bk.Term, C.Canon.term(El.Term.shift(a, k, d), d), C.Canon.term(a, d), view.canon_shift(a, k, d)) :
        {Bk.Term.Min{_, C.Canon.term(El.Term.shift(b, k, d), d)} == Bk.Term.Min{C.Canon.term(a, d), C.Canon.term(b, d)} : Bk.Term}
      %Equal.sym(Bk.Term, C.Canon.term(El.Term.shift(b, k, d), d), C.Canon.term(b, d), view.canon_shift(b, k, d)) :
        {Bk.Term.Min{C.Canon.term(a, d), _} == Bk.Term.Min{C.Canon.term(a, d), C.Canon.term(b, d)} : Bk.Term}
      {==}
    case Bk.Term.All{q, +A, +B}:
      %Equal.sym(Bk.Term, C.Canon.term(El.Term.shift(A, k, d), d), C.Canon.term(A, d), view.canon_shift(A, k, d)) :
        {Bk.Term.All{q, _, C.Canon.term(El.Term.shift(B, k, 1n+d), 1n+d)} == Bk.Term.All{q, C.Canon.term(A, d), C.Canon.term(B, 1n+d)} : Bk.Term}
      %Equal.sym(Bk.Term, C.Canon.term(El.Term.shift(B, k, 1n+d), 1n+d), C.Canon.term(B, 1n+d), view.canon_shift(B, k, 1n+d)) :
        {Bk.Term.All{q, C.Canon.term(A, d), _} == Bk.Term.All{q, C.Canon.term(A, d), C.Canon.term(B, 1n+d)} : Bk.Term}
      {==}
    case Bk.Term.Lam{q, +f}:
      Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.Lam{q, z}, C.Canon.term(El.Term.shift(f, k, 1n+d), 1n+d), C.Canon.term(f, 1n+d), view.canon_shift(f, k, 1n+d))
    case Bk.Term.App{q, +f, +x}:
      %Equal.sym(Bk.Term, C.Canon.term(El.Term.shift(f, k, d), d), C.Canon.term(f, d), view.canon_shift(f, k, d)) :
        {Bk.Term.App{q, _, C.Canon.term(El.Term.shift(x, k, d), d)} == Bk.Term.App{q, C.Canon.term(f, d), C.Canon.term(x, d)} : Bk.Term}
      %Equal.sym(Bk.Term, C.Canon.term(El.Term.shift(x, k, d), d), C.Canon.term(x, d), view.canon_shift(x, k, d)) :
        {Bk.Term.App{q, C.Canon.term(f, d), _} == Bk.Term.App{q, C.Canon.term(f, d), C.Canon.term(x, d)} : Bk.Term}
      {==}
    case Bk.Term.Sig{q, +A, +B}:
      %Equal.sym(Bk.Term, C.Canon.term(El.Term.shift(A, k, d), d), C.Canon.term(A, d), view.canon_shift(A, k, d)) :
        {Bk.Term.Sig{q, _, C.Canon.term(El.Term.shift(B, k, 1n+d), 1n+d)} == Bk.Term.Sig{q, C.Canon.term(A, d), C.Canon.term(B, 1n+d)} : Bk.Term}
      %Equal.sym(Bk.Term, C.Canon.term(El.Term.shift(B, k, 1n+d), 1n+d), C.Canon.term(B, 1n+d), view.canon_shift(B, k, 1n+d)) :
        {Bk.Term.Sig{q, C.Canon.term(A, d), _} == Bk.Term.Sig{q, C.Canon.term(A, d), C.Canon.term(B, 1n+d)} : Bk.Term}
      {==}
    case Bk.Term.Tup{q, +a, +b}:
      %Equal.sym(Bk.Term, C.Canon.term(El.Term.shift(a, k, d), d), C.Canon.term(a, d), view.canon_shift(a, k, d)) :
        {Bk.Term.Tup{q, _, C.Canon.term(El.Term.shift(b, k, d), d)} == Bk.Term.Tup{q, C.Canon.term(a, d), C.Canon.term(b, d)} : Bk.Term}
      %Equal.sym(Bk.Term, C.Canon.term(El.Term.shift(b, k, d), d), C.Canon.term(b, d), view.canon_shift(b, k, d)) :
        {Bk.Term.Tup{q, C.Canon.term(a, d), _} == Bk.Term.Tup{q, C.Canon.term(a, d), C.Canon.term(b, d)} : Bk.Term}
      {==}
    case Bk.Term.Prj{+h}:
      Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.Prj{z}, C.Canon.term(El.Term.shift(h, k, d), d), C.Canon.term(h, d), view.canon_shift(h, k, d))
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{nm, +h, +m}:
      %Equal.sym(Bk.Term, C.Canon.term(El.Term.shift(h, k, d), d), C.Canon.term(h, d), view.canon_shift(h, k, d)) :
        {Bk.Term.Mat{nm, _, C.Canon.term(El.Term.shift(m, k, d), d)} == Bk.Term.Mat{nm, C.Canon.term(h, d), C.Canon.term(m, d)} : Bk.Term}
      %Equal.sym(Bk.Term, C.Canon.term(El.Term.shift(m, k, d), d), C.Canon.term(m, d), view.canon_shift(m, k, d)) :
        {Bk.Term.Mat{nm, C.Canon.term(h, d), _} == Bk.Term.Mat{nm, C.Canon.term(h, d), C.Canon.term(m, d)} : Bk.Term}
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+a, +b, +T}:
      %Equal.sym(Bk.Term, C.Canon.term(El.Term.shift(a, k, d), d), C.Canon.term(a, d), view.canon_shift(a, k, d)) :
        {Bk.Term.Eql{_, C.Canon.term(El.Term.shift(b, k, d), d), C.Canon.term(El.Term.shift(T, k, d), d)} ==
          Bk.Term.Eql{C.Canon.term(a, d), C.Canon.term(b, d), C.Canon.term(T, d)} : Bk.Term}
      %Equal.sym(Bk.Term, C.Canon.term(El.Term.shift(b, k, d), d), C.Canon.term(b, d), view.canon_shift(b, k, d)) :
        {Bk.Term.Eql{C.Canon.term(a, d), _, C.Canon.term(El.Term.shift(T, k, d), d)} ==
          Bk.Term.Eql{C.Canon.term(a, d), C.Canon.term(b, d), C.Canon.term(T, d)} : Bk.Term}
      %Equal.sym(Bk.Term, C.Canon.term(El.Term.shift(T, k, d), d), C.Canon.term(T, d), view.canon_shift(T, k, d)) :
        {Bk.Term.Eql{C.Canon.term(a, d), C.Canon.term(b, d), _} ==
          Bk.Term.Eql{C.Canon.term(a, d), C.Canon.term(b, d), C.Canon.term(T, d)} : Bk.Term}
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+e, +P, +f}:
      %Equal.sym(Bk.Term, C.Canon.term(El.Term.shift(e, k, d), d), C.Canon.term(e, d), view.canon_shift(e, k, d)) :
        {Bk.Term.Rwt{_, C.Canon.term(El.Term.shift(P, k, 2n+d), 2n+d), C.Canon.term(El.Term.shift(f, k, d), d)} ==
          Bk.Term.Rwt{C.Canon.term(e, d), C.Canon.term(P, 2n+d), C.Canon.term(f, d)} : Bk.Term}
      %Equal.sym(Bk.Term, C.Canon.term(El.Term.shift(P, k, 2n+d), 2n+d), C.Canon.term(P, 2n+d), view.canon_shift(P, k, 2n+d)) :
        {Bk.Term.Rwt{C.Canon.term(e, d), _, C.Canon.term(El.Term.shift(f, k, d), d)} ==
          Bk.Term.Rwt{C.Canon.term(e, d), C.Canon.term(P, 2n+d), C.Canon.term(f, d)} : Bk.Term}
      %Equal.sym(Bk.Term, C.Canon.term(El.Term.shift(f, k, d), d), C.Canon.term(f, d), view.canon_shift(f, k, d)) :
        {Bk.Term.Rwt{C.Canon.term(e, d), C.Canon.term(P, 2n+d), _} ==
          Bk.Term.Rwt{C.Canon.term(e, d), C.Canon.term(P, 2n+d), C.Canon.term(f, d)} : Bk.Term}
      {==}

def view.data_shift(+t: Bk.Term, +k: Nat, +d: Nat) -> {El.Term.is_data(El.Term.shift(t, k, d)) == El.Term.is_data(t) : Bool}:
  Equal.trans(Bool, El.Term.is_data(El.Term.shift(t, k, d)), El.Term.is_data(C.Canon.term(El.Term.shift(t, k, d), d)), El.Term.is_data(t),
    Equal.sym(Bool, El.Term.is_data(C.Canon.term(El.Term.shift(t, k, d), d)), El.Term.is_data(El.Term.shift(t, k, d)),
      C.canon.data(El.Term.shift(t, k, d), d)),
    Equal.trans(Bool, El.Term.is_data(C.Canon.term(El.Term.shift(t, k, d), d)), El.Term.is_data(C.Canon.term(t, d)), El.Term.is_data(t),
      Equal.cong(Bk.Term, Bool, u => El.Term.is_data(u), C.Canon.term(El.Term.shift(t, k, d), d), C.Canon.term(t, d), view.canon_shift(t, k, d)),
      C.canon.data(t, d)))

def view.vals_shift(+ds: List<&2, Bk.Def>, +t: Bk.Term, +k: Nat, +d: Nat) ->
  {El.Eval.vals(ds, El.Term.shift(t, k, d), False{}) == El.Eval.vals(ds, t, False{}) : Bool}:
  Equal.trans(Bool, El.Eval.vals(ds, El.Term.shift(t, k, d), False{}), El.Eval.vals(ds, C.Canon.term(El.Term.shift(t, k, d), d), False{}),
    El.Eval.vals(ds, t, False{}),
    Equal.sym(Bool, El.Eval.vals(ds, C.Canon.term(El.Term.shift(t, k, d), d), False{}), El.Eval.vals(ds, El.Term.shift(t, k, d), False{}),
      C.canon.vals(ds, El.Term.shift(t, k, d), d, False{})),
    Equal.trans(Bool, El.Eval.vals(ds, C.Canon.term(El.Term.shift(t, k, d), d), False{}), El.Eval.vals(ds, C.Canon.term(t, d), False{}),
      El.Eval.vals(ds, t, False{}),
      Equal.cong(Bk.Term, Bool, u => El.Eval.vals(ds, u, False{}), C.Canon.term(El.Term.shift(t, k, d), d), C.Canon.term(t, d), view.canon_shift(t, k, d)),
      C.canon.vals(ds, t, d, False{})))

def view.q_ok_shift(+q: U32, t: Bk.Term, +k: Nat, +d: Nat) ->
  {Hp.V.q.ok(q, El.Term.shift(t, k, d)) == Hp.V.q.ok(q, t) : Bool}:
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def view.leaf.shift(+x: Hp.Cx, +z: Bool, +n: U32, +d: Nat, +k: Nat, t: Bk.Term,
  +hr: {U32.is_eq(Hp.V.tag(t), 0) == False{} : Bool}) ->
  {Hp.V.leaf.ok(x, z, n, Nat.add(d, k), El.Term.shift(t, k, d)) == Hp.V.leaf.ok(x, z, n, d, t) : Bool}:
  match t:
    case Bk.Term.Var{i}:
      K.bool.tf({Hp.V.leaf.ok(x, z, n, Nat.add(d, k), El.Term.shift(Bk.Term.Var{i}, k, d)) == Hp.V.leaf.ok(x, z, n, d, Bk.Term.Var{i}) : Bool}, hr)
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def view.rc.var(+f: Nat, +m: Cr.Cir.Cells, +c: U32, +d: Nat,
  +eg: {Hp.Tg(m, c) == 0 : U32}, +hr: {Hp.V.rc(1n+f, m, c, d) == True{} : Bool}) ->
  {U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d) == True{} : Bool}:
  (%eg : {Bool.pick(Bool, U32.is_zero(_), U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d),
    Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(_, 2n)))) &&
    Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(_, 3n)))) &&
    Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 4), Hp.V.rc(f, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(_, 4n))))) == True{} : Bool}; hr)

def view.bit_ok(+tg_m: U32, +tg: U32, +bit: U32, +eg: {tg_m == tg : U32},
  +h: {U32.is_zero(U32.and(Hs.Tbl.mask(tg), bit)) == False{} : Bool}) ->
  {U32.is_zero(U32.and(Hs.Tbl.mask(tg_m), bit)) == False{} : Bool}:
  %Equal.sym(U32, tg_m, tg, eg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), bit)) == False{} : Bool}
  h

def view.rc.child2(+f: Nat, +m: Cr.Cir.Cells, +c: U32, +d: Nat,
  +hb: {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool},
  +htg: {U32.is_zero(Hp.Tg(m, c)) == False{} : Bool},
  +h1: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 1)) == False{} : Bool},
  +hr: {Hp.V.rc(1n+f, m, c, d) == True{} : Bool}) ->
  {Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) == True{} : Bool}:
  +emk = view.mask.no_build(m, c, hb)
  +mk = Hp.V.mask(m, c)
  +r2 = view.bool.and3_1(
    Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))),
    Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))),
    Hp.V.rc.kid(U32.and(mk, 4), Hp.V.rc(f, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n)))),
    (%htg : {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d),
      Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
      Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) &&
      Hp.V.rc.kid(U32.and(mk, 4), Hp.V.rc(f, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))))) == True{} : Bool}; hr))
  (%h1 : {Bool.or(_, Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) == True{} : Bool};
    (%emk : {Bool.or(U32.is_zero(U32.and(_, 1)), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) == True{} : Bool}; r2))

def view.rc.child3(+f: Nat, +m: Cr.Cir.Cells, +c: U32, +d: Nat,
  +hb: {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool},
  +htg: {U32.is_zero(Hp.Tg(m, c)) == False{} : Bool},
  +h2: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 2)) == False{} : Bool},
  +hr: {Hp.V.rc(1n+f, m, c, d) == True{} : Bool}) ->
  {Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == True{} : Bool}:
  +emk = view.mask.no_build(m, c, hb)
  +mk = Hp.V.mask(m, c)
  +r3 = view.bool.and3_2(
    Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))),
    Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))),
    Hp.V.rc.kid(U32.and(mk, 4), Hp.V.rc(f, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n)))),
    (%htg : {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d),
      Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
      Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) &&
      Hp.V.rc.kid(U32.and(mk, 4), Hp.V.rc(f, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))))) == True{} : Bool}; hr))
  (%h2 : {Bool.or(_, Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) == True{} : Bool};
    (%emk : {Bool.or(U32.is_zero(U32.and(_, 2)), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) == True{} : Bool}; r3))

def view.rc.child4(+f: Nat, +m: Cr.Cir.Cells, +c: U32, +d: Nat,
  +hb: {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool},
  +htg: {U32.is_zero(Hp.Tg(m, c)) == False{} : Bool},
  +h4: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 4)) == False{} : Bool},
  +hr: {Hp.V.rc(1n+f, m, c, d) == True{} : Bool}) ->
  {Hp.V.rc(f, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))) == True{} : Bool}:
  +emk = view.mask.no_build(m, c, hb)
  +mk = Hp.V.mask(m, c)
  +r4 = view.bool.and3_3(
    Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))),
    Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))),
    Hp.V.rc.kid(U32.and(mk, 4), Hp.V.rc(f, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n)))),
    (%htg : {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d),
      Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
      Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) &&
      Hp.V.rc.kid(U32.and(mk, 4), Hp.V.rc(f, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))))) == True{} : Bool}; hr))
  (%h4 : {Bool.or(_, Hp.V.rc(f, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n)))) == True{} : Bool};
    (%emk : {Bool.or(U32.is_zero(U32.and(_, 4)), Hp.V.rc(f, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n)))) == True{} : Bool}; r4))

def view.rc.c2(+f: Nat, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +d2: Nat, +tg: U32,
  +hb: {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool}, +eg: {Hp.Tg(m, c) == tg : U32},
  +h0: {U32.is_zero(tg) == False{} : Bool}, +h1: {U32.is_zero(U32.and(Hs.Tbl.mask(tg), 1)) == False{} : Bool},
  +ed: {Nat.add(d, Hs.Tbl.bind(tg, 2n)) == d2 : Nat}, +hr: {Hp.V.rc(1n+f, m, c, d) == True{} : Bool}) ->
  {Hp.V.rc(f, m, Hp.Fd(2n, m, c), d2) == True{} : Bool}:
  (%ed : {Hp.V.rc(f, m, Hp.Fd(2n, m, c), _) == True{} : Bool};
    (%eg : {Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(_, 2n))) == True{} : Bool};
      view.rc.child2(f, m, c, d, hb, (%Equal.sym(U32, Hp.Tg(m, c), tg, eg) : {U32.is_zero(_) == False{} : Bool}; h0),
        view.bit_ok(Hp.Tg(m, c), tg, 1, eg, h1), hr)))

def view.rc.c3(+f: Nat, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +d2: Nat, +tg: U32,
  +hb: {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool}, +eg: {Hp.Tg(m, c) == tg : U32},
  +h0: {U32.is_zero(tg) == False{} : Bool}, +h2: {U32.is_zero(U32.and(Hs.Tbl.mask(tg), 2)) == False{} : Bool},
  +ed: {Nat.add(d, Hs.Tbl.bind(tg, 3n)) == d2 : Nat}, +hr: {Hp.V.rc(1n+f, m, c, d) == True{} : Bool}) ->
  {Hp.V.rc(f, m, Hp.Fd(3n, m, c), d2) == True{} : Bool}:
  (%ed : {Hp.V.rc(f, m, Hp.Fd(3n, m, c), _) == True{} : Bool};
    (%eg : {Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(_, 3n))) == True{} : Bool};
      view.rc.child3(f, m, c, d, hb, (%Equal.sym(U32, Hp.Tg(m, c), tg, eg) : {U32.is_zero(_) == False{} : Bool}; h0),
        view.bit_ok(Hp.Tg(m, c), tg, 2, eg, h2), hr)))

def view.rc.c4(+f: Nat, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +d2: Nat, +tg: U32,
  +hb: {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool}, +eg: {Hp.Tg(m, c) == tg : U32},
  +h0: {U32.is_zero(tg) == False{} : Bool}, +h4: {U32.is_zero(U32.and(Hs.Tbl.mask(tg), 4)) == False{} : Bool},
  +ed: {Nat.add(d, Hs.Tbl.bind(tg, 4n)) == d2 : Nat}, +hr: {Hp.V.rc(1n+f, m, c, d) == True{} : Bool}) ->
  {Hp.V.rc(f, m, Hp.Fd(4n, m, c), d2) == True{} : Bool}:
  (%ed : {Hp.V.rc(f, m, Hp.Fd(4n, m, c), _) == True{} : Bool};
    (%eg : {Hp.V.rc(f, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(_, 4n))) == True{} : Bool};
      view.rc.child4(f, m, c, d, hb, (%Equal.sym(U32, Hp.Tg(m, c), tg, eg) : {U32.is_zero(_) == False{} : Bool}; h0),
        view.bit_ok(Hp.Tg(m, c), tg, 4, eg, h4), hr)))

def view.mk1.shift(k: Bk.Term -> Bk.Term, r: Maybe<&2, Bk.Term>, +s: Maybe<&2, Bk.Term>, +t: Bk.Term, +n: Nat, +d: Nat, +d1: Nat,
  hsh: @a: Bk.Term -> {El.Term.shift(k(a), n, d) == k(El.Term.shift(a, n, d1)) : Bk.Term},
  ih: @a: Bk.Term -> {r == Some{a} : Maybe<&2, Bk.Term>} -> {s == Some{El.Term.shift(a, n, d1)} : Maybe<&2, Bk.Term>},
  +e: {Hp.V.mk1(k, r) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.mk1(k, s) == Some{El.Term.shift(t, n, d)} : Maybe<&2, Bk.Term>}:
  match r:
    case Some{+a}:
      %view.maybe.inj(Bk.Term, k(a), t, e) : {Hp.V.mk1(k, s) == Some{El.Term.shift(_, n, d)} : Maybe<&2, Bk.Term>}
      %Equal.sym(Maybe<&2, Bk.Term>, s, Some{El.Term.shift(a, n, d1)}, ih(a, {==})) : {Hp.V.mk1(k, _) == Some{El.Term.shift(k(a), n, d)} : Maybe<&2, Bk.Term>}
      Equal.cong(Bk.Term, Maybe<&2, Bk.Term>, z => Some{z}, k(El.Term.shift(a, n, d1)), El.Term.shift(k(a), n, d),
        Equal.sym(Bk.Term, El.Term.shift(k(a), n, d), k(El.Term.shift(a, n, d1)), hsh(a)))
    case None{}:
      view.maybe.absurd(Bk.Term, {Hp.V.mk1(k, s) == Some{El.Term.shift(t, n, d)} : Maybe<&2, Bk.Term>}, t, e)

def view.mk2.shift(k: Bk.Term -> Bk.Term -> Bk.Term, r1: Maybe<&2, Bk.Term>, r2: Maybe<&2, Bk.Term>,
  +s1: Maybe<&2, Bk.Term>, +s2: Maybe<&2, Bk.Term>, +t: Bk.Term, +n: Nat, +d: Nat, +d1: Nat, +d2: Nat,
  hsh: @a: Bk.Term -> @b: Bk.Term -> {El.Term.shift(k(a, b), n, d) == k(El.Term.shift(a, n, d1), El.Term.shift(b, n, d2)) : Bk.Term},
  ih1: @a: Bk.Term -> {r1 == Some{a} : Maybe<&2, Bk.Term>} -> {s1 == Some{El.Term.shift(a, n, d1)} : Maybe<&2, Bk.Term>},
  ih2: @b: Bk.Term -> {r2 == Some{b} : Maybe<&2, Bk.Term>} -> {s2 == Some{El.Term.shift(b, n, d2)} : Maybe<&2, Bk.Term>},
  +e: {Hp.V.mk2(k, r1, r2) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.mk2(k, s1, s2) == Some{El.Term.shift(t, n, d)} : Maybe<&2, Bk.Term>}:
  match r1 r2:
    case Some{+a} Some{+b}:
      %view.maybe.inj(Bk.Term, k(a, b), t, e) : {Hp.V.mk2(k, s1, s2) == Some{El.Term.shift(_, n, d)} : Maybe<&2, Bk.Term>}
      %Equal.sym(Maybe<&2, Bk.Term>, s1, Some{El.Term.shift(a, n, d1)}, ih1(a, {==})) : {Hp.V.mk2(k, _, s2) == Some{El.Term.shift(k(a, b), n, d)} : Maybe<&2, Bk.Term>}
      %Equal.sym(Maybe<&2, Bk.Term>, s2, Some{El.Term.shift(b, n, d2)}, ih2(b, {==})) : {Hp.V.mk2(k, Some{El.Term.shift(a, n, d1)}, _) == Some{El.Term.shift(k(a, b), n, d)} : Maybe<&2, Bk.Term>}
      Equal.cong(Bk.Term, Maybe<&2, Bk.Term>, z => Some{z}, k(El.Term.shift(a, n, d1), El.Term.shift(b, n, d2)), El.Term.shift(k(a, b), n, d),
        Equal.sym(Bk.Term, El.Term.shift(k(a, b), n, d), k(El.Term.shift(a, n, d1), El.Term.shift(b, n, d2)), hsh(a, b)))
    case Some{_} None{}:
      view.maybe.absurd(Bk.Term, {Hp.V.mk2(k, s1, s2) == Some{El.Term.shift(t, n, d)} : Maybe<&2, Bk.Term>}, t, e)
    case None{} _:
      view.maybe.absurd(Bk.Term, {Hp.V.mk2(k, s1, s2) == Some{El.Term.shift(t, n, d)} : Maybe<&2, Bk.Term>}, t, e)

def view.mk3.shift(k: Bk.Term -> Bk.Term -> Bk.Term -> Bk.Term, r1: Maybe<&2, Bk.Term>, r2: Maybe<&2, Bk.Term>, r3: Maybe<&2, Bk.Term>,
  +s1: Maybe<&2, Bk.Term>, +s2: Maybe<&2, Bk.Term>, +s3: Maybe<&2, Bk.Term>, +t: Bk.Term, +n: Nat, +d: Nat, +d1: Nat, +d2: Nat, +d3: Nat,
  hsh: @a: Bk.Term -> @b: Bk.Term -> @c: Bk.Term -> {El.Term.shift(k(a, b, c), n, d) == k(El.Term.shift(a, n, d1), El.Term.shift(b, n, d2), El.Term.shift(c, n, d3)) : Bk.Term},
  ih1: @a: Bk.Term -> {r1 == Some{a} : Maybe<&2, Bk.Term>} -> {s1 == Some{El.Term.shift(a, n, d1)} : Maybe<&2, Bk.Term>},
  ih2: @b: Bk.Term -> {r2 == Some{b} : Maybe<&2, Bk.Term>} -> {s2 == Some{El.Term.shift(b, n, d2)} : Maybe<&2, Bk.Term>},
  ih3: @c: Bk.Term -> {r3 == Some{c} : Maybe<&2, Bk.Term>} -> {s3 == Some{El.Term.shift(c, n, d3)} : Maybe<&2, Bk.Term>},
  +e: {Hp.V.mk3(k, r1, r2, r3) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.mk3(k, s1, s2, s3) == Some{El.Term.shift(t, n, d)} : Maybe<&2, Bk.Term>}:
  match r1 r2 r3:
    case Some{+a} Some{+b} Some{+c}:
      %view.maybe.inj(Bk.Term, k(a, b, c), t, e) : {Hp.V.mk3(k, s1, s2, s3) == Some{El.Term.shift(_, n, d)} : Maybe<&2, Bk.Term>}
      %Equal.sym(Maybe<&2, Bk.Term>, s1, Some{El.Term.shift(a, n, d1)}, ih1(a, {==})) : {Hp.V.mk3(k, _, s2, s3) == Some{El.Term.shift(k(a, b, c), n, d)} : Maybe<&2, Bk.Term>}
      %Equal.sym(Maybe<&2, Bk.Term>, s2, Some{El.Term.shift(b, n, d2)}, ih2(b, {==})) : {Hp.V.mk3(k, Some{El.Term.shift(a, n, d1)}, _, s3) == Some{El.Term.shift(k(a, b, c), n, d)} : Maybe<&2, Bk.Term>}
      %Equal.sym(Maybe<&2, Bk.Term>, s3, Some{El.Term.shift(c, n, d3)}, ih3(c, {==})) : {Hp.V.mk3(k, Some{El.Term.shift(a, n, d1)}, Some{El.Term.shift(b, n, d2)}, _) == Some{El.Term.shift(k(a, b, c), n, d)} : Maybe<&2, Bk.Term>}
      Equal.cong(Bk.Term, Maybe<&2, Bk.Term>, z => Some{z}, k(El.Term.shift(a, n, d1), El.Term.shift(b, n, d2), El.Term.shift(c, n, d3)), El.Term.shift(k(a, b, c), n, d),
        Equal.sym(Bk.Term, El.Term.shift(k(a, b, c), n, d), k(El.Term.shift(a, n, d1), El.Term.shift(b, n, d2), El.Term.shift(c, n, d3)), hsh(a, b, c)))
    case Some{_} Some{_} None{}:
      view.maybe.absurd(Bk.Term, {Hp.V.mk3(k, s1, s2, s3) == Some{El.Term.shift(t, n, d)} : Maybe<&2, Bk.Term>}, t, e)
    case Some{_} None{} _:
      view.maybe.absurd(Bk.Term, {Hp.V.mk3(k, s1, s2, s3) == Some{El.Term.shift(t, n, d)} : Maybe<&2, Bk.Term>}, t, e)
    case None{} _ _:
      view.maybe.absurd(Bk.Term, {Hp.V.mk3(k, s1, s2, s3) == Some{El.Term.shift(t, n, d)} : Maybe<&2, Bk.Term>}, t, e)

def view.mat.shift(nm: Maybe<&2, List<&2, Word(8n)>>, r1: Maybe<&2, Bk.Term>, r2: Maybe<&2, Bk.Term>,
  +s1: Maybe<&2, Bk.Term>, +s2: Maybe<&2, Bk.Term>, +t: Bk.Term, +n: Nat, +d: Nat,
  ih1: @a: Bk.Term -> {r1 == Some{a} : Maybe<&2, Bk.Term>} -> {s1 == Some{El.Term.shift(a, n, d)} : Maybe<&2, Bk.Term>},
  ih2: @b: Bk.Term -> {r2 == Some{b} : Maybe<&2, Bk.Term>} -> {s2 == Some{El.Term.shift(b, n, d)} : Maybe<&2, Bk.Term>},
  +e: {Hp.V.mat(nm, r1, r2) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.mat(nm, s1, s2) == Some{El.Term.shift(t, n, d)} : Maybe<&2, Bk.Term>}:
  match nm r1 r2:
    case Some{+j} Some{+a} Some{+b}:
      %view.maybe.inj(Bk.Term, Bk.Term.Mat{j, a, b}, t, e) :
        {Hp.V.mat(Some{j}, s1, s2) == Some{El.Term.shift(_, n, d)} : Maybe<&2, Bk.Term>}
      %Equal.sym(Maybe<&2, Bk.Term>, s1, Some{El.Term.shift(a, n, d)}, ih1(a, {==})) :
        {Hp.V.mat(Some{j}, _, s2) == Some{Bk.Term.Mat{j, El.Term.shift(a, n, d), El.Term.shift(b, n, d)}} : Maybe<&2, Bk.Term>}
      %Equal.sym(Maybe<&2, Bk.Term>, s2, Some{El.Term.shift(b, n, d)}, ih2(b, {==})) :
        {Hp.V.mat(Some{j}, Some{El.Term.shift(a, n, d)}, _) == Some{Bk.Term.Mat{j, El.Term.shift(a, n, d), El.Term.shift(b, n, d)}} : Maybe<&2, Bk.Term>}
      {==}
    case Some{_} Some{_} None{}:
      view.maybe.absurd(Bk.Term, {Hp.V.mat(nm, s1, s2) == Some{El.Term.shift(t, n, d)} : Maybe<&2, Bk.Term>}, t, e)
    case Some{_} None{} _:
      view.maybe.absurd(Bk.Term, {Hp.V.mat(nm, s1, s2) == Some{El.Term.shift(t, n, d)} : Maybe<&2, Bk.Term>}, t, e)
    case None{} _ _:
      view.maybe.absurd(Bk.Term, {Hp.V.mat(nm, s1, s2) == Some{El.Term.shift(t, n, d)} : Maybe<&2, Bk.Term>}, t, e)

def view.ref.shift(+inside: Bool, +r: Maybe<&2, Bk.Term>, +t: Bk.Term, +n: Nat, +d: Nat,
  +e: {Hp.V.ref(inside, r) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.ref(inside, r) == Some{El.Term.shift(t, n, d)} : Maybe<&2, Bk.Term>}:
  view.ref.elim(inside, r, t, {Hp.V.ref(inside, r) == Some{El.Term.shift(t, n, d)} : Maybe<&2, Bk.Term>}, e,
    nm => et =>
      Equal.trans(Maybe<&2, Bk.Term>, Hp.V.ref(inside, r), Some{t}, Some{El.Term.shift(t, n, d)}, e,
        (%et : {Some{_} == Some{El.Term.shift(_, n, d)} : Maybe<&2, Bk.Term>}; {==})))

def view.enu.shift(+inside: Bool, +r: Maybe<&2, Bk.Term>, +t: Bk.Term, +n: Nat, +d: Nat,
  +e: {Hp.V.enu(inside, r) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.enu(inside, r) == Some{El.Term.shift(t, n, d)} : Maybe<&2, Bk.Term>}:
  view.enu.elim(inside, r, t, {Hp.V.enu(inside, r) == Some{El.Term.shift(t, n, d)} : Maybe<&2, Bk.Term>}, e,
    ks => et =>
      Equal.trans(Maybe<&2, Bk.Term>, Hp.V.enu(inside, r), Some{t}, Some{El.Term.shift(t, n, d)}, e,
        (%et : {Some{_} == Some{El.Term.shift(_, n, d)} : Maybe<&2, Bk.Term>}; {==})))

def view.lab.shift(nm: Maybe<&2, List<&2, Word(8n)>>, +t: Bk.Term, +n: Nat, +d: Nat,
  +e: {Hp.V.lab(nm) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.lab(nm) == Some{El.Term.shift(t, n, d)} : Maybe<&2, Bk.Term>}:
  match nm:
    case Some{+k}:
      %view.maybe.inj(Bk.Term, Bk.Term.Lab{k}, t, e) :
        {Some{Bk.Term.Lab{k}} == Some{El.Term.shift(_, n, d)} : Maybe<&2, Bk.Term>}
      {==}
    case None{}:
      view.maybe.absurd(Bk.Term, {Hp.V.lab(None{}) == Some{El.Term.shift(t, n, d)} : Maybe<&2, Bk.Term>}, t, e)

def view.deeper.build(tag: Nat, +f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +k: Nat, +q: Bk.Quan, +t: Bk.Term,
  +et: {U32.to_nat(Hp.Tg(m, c)) == tag : Nat},
  +hb: {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool},
  +hr: {Hp.V.rc(1n+f, m, c, d) == True{} : Bool},
  ih2: @d0: Nat -> @u: Bk.Term -> {Hp.V.rc(f, m, Hp.Fd(2n, m, c), d0) == True{} : Bool} ->
    {Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d0) == Some{u} : Maybe<&2, Bk.Term>} ->
    {Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), Nat.add(d0, k)) == Some{El.Term.shift(u, k, d0)} : Maybe<&2, Bk.Term>},
  ih3: @d0: Nat -> @u: Bk.Term -> {Hp.V.rc(f, m, Hp.Fd(3n, m, c), d0) == True{} : Bool} ->
    {Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), d0) == Some{u} : Maybe<&2, Bk.Term>} ->
    {Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), Nat.add(d0, k)) == Some{El.Term.shift(u, k, d0)} : Maybe<&2, Bk.Term>},
  ih4: @d0: Nat -> @u: Bk.Term -> {Hp.V.rc(f, m, Hp.Fd(4n, m, c), d0) == True{} : Bool} ->
    {Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), d0) == Some{u} : Maybe<&2, Bk.Term>} ->
    {Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), Nat.add(d0, k)) == Some{El.Term.shift(u, k, d0)} : Maybe<&2, Bk.Term>},
  +eb: {Hp.V.build(tag, x, m, c, d, q, e2 => Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), e2),
    e3 => Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), e3), e4 => Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), e4)) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.build(tag, x, m, c, Nat.add(d, k), q, e2 => Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), e2),
    e3 => Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), e3), e4 => Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), e4)) == Some{El.Term.shift(t, k, d)} : Maybe<&2, Bk.Term>}:
  match tag:
    case 0n:
      +rv = view.rc.var(f, m, c, d, view.u32.to_nat_inj(Hp.Tg(m, c), 0, et), hr)
      K.bool.case(U32.is_zero(Hp.Fv(m, c)),
        {Some{Bk.Term.Var{Bool.pick(Nat, U32.is_zero(Hp.Fv(m, c)), Nat.add(d, k), U32.to_nat(Hp.Fd(2n, m, c)))}} == Some{El.Term.shift(t, k, d)} : Maybe<&2, Bk.Term>},
        hz =>
          +et0 = view.maybe.inj(Bk.Term, Bk.Term.Var{d}, t,
            (%hz : {Some{Bk.Term.Var{Bool.pick(Nat, _, d, U32.to_nat(Hp.Fd(2n, m, c)))}} == Some{t} : Maybe<&2, Bk.Term>}; eb))
          %Equal.sym(Bool, U32.is_zero(Hp.Fv(m, c)), True{}, hz) :
            {Some{Bk.Term.Var{Bool.pick(Nat, _, Nat.add(d, k), U32.to_nat(Hp.Fd(2n, m, c)))}} == Some{El.Term.shift(t, k, d)} : Maybe<&2, Bk.Term>}
          %et0 : {Some{Bk.Term.Var{Nat.add(d, k)}} == Some{El.Term.shift(_, k, d)} : Maybe<&2, Bk.Term>}
          %Equal.sym(Bool, Nat.is_lt(d, d), False{}, view.nat.lt_self(d)) : {Some{Bk.Term.Var{Nat.add(d, k)}} == Some{Bk.Term.Var{El.Term.shift.at(_, d, k)}} : Maybe<&2, Bk.Term>}
          {==},
        hnz =>
          +et0 = view.maybe.inj(Bk.Term, Bk.Term.Var{U32.to_nat(Hp.Fd(2n, m, c))}, t,
            (%hnz : {Some{Bk.Term.Var{Bool.pick(Nat, _, d, U32.to_nat(Hp.Fd(2n, m, c)))}} == Some{t} : Maybe<&2, Bk.Term>}; eb))
          %Equal.sym(Bool, U32.is_zero(Hp.Fv(m, c)), False{}, hnz) :
            {Some{Bk.Term.Var{Bool.pick(Nat, _, Nat.add(d, k), U32.to_nat(Hp.Fd(2n, m, c)))}} == Some{El.Term.shift(t, k, d)} : Maybe<&2, Bk.Term>}
          %et0 :
            {Some{Bk.Term.Var{U32.to_nat(Hp.Fd(2n, m, c))}} == Some{El.Term.shift(_, k, d)} : Maybe<&2, Bk.Term>}
          %Equal.sym(Bool, Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d), True{},
            (%hnz : {Bool.or(_, Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d)) == True{} : Bool}; rv)) :
            {Some{Bk.Term.Var{U32.to_nat(Hp.Fd(2n, m, c))}} == Some{Bk.Term.Var{El.Term.shift.at(_, U32.to_nat(Hp.Fd(2n, m, c)), k)}} : Maybe<&2, Bk.Term>}
          {==})
    case 1n:
      view.ref.shift(U32.is_le(c, Hp.Cx.im(x)), Hp.V.img.at(Hp.Cx.img(x), c), t, k, d, eb)
    case 2n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 2, et)
      +hrc2 = view.rc.c2(f, m, c, d, d, 2, hb, eg, {==}, {==}, view.nat.add_0(d), hr)
      +hrc3 = view.rc.c3(f, m, c, d, d, 2, hb, eg, {==}, {==}, view.nat.add_0(d), hr)
      view.mk2.shift(a => b => Bk.Term.Ann{a, b},
        Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), d),
        Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, k)), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), Nat.add(d, k)),
        t, k, d, d, d, a => b => {==}, a => er => ih2(d, a, hrc2, er), b => er => ih3(d, b, hrc3, er), eb)
    case 3n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 3, et)
      +hrc2 = view.rc.c2(f, m, c, d, d, 3, hb, eg, {==}, {==}, view.nat.add_0(d), hr)
      +hrc3 = view.rc.c3(f, m, c, d, 1n+d, 3, hb, eg, {==}, {==}, view.nat.add_1(d), hr)
      view.mk2.shift(a => b => Bk.Term.Let{q, a, b},
        Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), 1n+d),
        Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, k)), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), 1n+Nat.add(d, k)),
        t, k, d, d, 1n+d, a => b => {==}, a => er => ih2(d, a, hrc2, er), b => er => ih3(1n+d, b, hrc3, er), eb)
    case 4n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 4, et)
      +hrc2 = view.rc.c2(f, m, c, d, d, 4, hb, eg, {==}, {==}, view.nat.add_0(d), hr)
      view.mk1.shift(a => Bk.Term.Typ{a},
        Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, k)),
        t, k, d, d, a => {==}, a => er => ih2(d, a, hrc2, er), eb)
    case 5n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 5, et)
      +hrc2 = view.rc.c2(f, m, c, d, d, 5, hb, eg, {==}, {==}, view.nat.add_0(d), hr)
      +hrc3 = view.rc.c3(f, m, c, d, d, 5, hb, eg, {==}, {==}, view.nat.add_0(d), hr)
      view.mk2.shift(a => b => Bk.Term.Min{a, b},
        Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), d),
        Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, k)), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), Nat.add(d, k)),
        t, k, d, d, d, a => b => {==}, a => er => ih2(d, a, hrc2, er), b => er => ih3(d, b, hrc3, er), eb)
    case 6n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 6, et)
      +hrc2 = view.rc.c2(f, m, c, d, d, 6, hb, eg, {==}, {==}, view.nat.add_0(d), hr)
      +hrc3 = view.rc.c3(f, m, c, d, 1n+d, 6, hb, eg, {==}, {==}, view.nat.add_1(d), hr)
      view.mk2.shift(a => b => Bk.Term.All{q, a, b},
        Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), 1n+d),
        Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, k)), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), 1n+Nat.add(d, k)),
        t, k, d, d, 1n+d, a => b => {==}, a => er => ih2(d, a, hrc2, er), b => er => ih3(1n+d, b, hrc3, er), eb)
    case 7n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 7, et)
      +hrc2 = view.rc.c2(f, m, c, d, 1n+d, 7, hb, eg, {==}, {==}, view.nat.add_1(d), hr)
      view.mk1.shift(a => Bk.Term.Lam{q, a},
        Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), 1n+d), Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), 1n+Nat.add(d, k)),
        t, k, d, 1n+d, a => {==}, a => er => ih2(1n+d, a, hrc2, er), eb)
    case 8n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 8, et)
      +hrc2 = view.rc.c2(f, m, c, d, d, 8, hb, eg, {==}, {==}, view.nat.add_0(d), hr)
      +hrc3 = view.rc.c3(f, m, c, d, d, 8, hb, eg, {==}, {==}, view.nat.add_0(d), hr)
      view.mk2.shift(a => b => Bk.Term.App{q, a, b},
        Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), d),
        Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, k)), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), Nat.add(d, k)),
        t, k, d, d, d, a => b => {==}, a => er => ih2(d, a, hrc2, er), b => er => ih3(d, b, hrc3, er), eb)
    case 9n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 9, et)
      +hrc2 = view.rc.c2(f, m, c, d, d, 9, hb, eg, {==}, {==}, view.nat.add_0(d), hr)
      +hrc3 = view.rc.c3(f, m, c, d, 1n+d, 9, hb, eg, {==}, {==}, view.nat.add_1(d), hr)
      view.mk2.shift(a => b => Bk.Term.Sig{q, a, b},
        Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), 1n+d),
        Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, k)), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), 1n+Nat.add(d, k)),
        t, k, d, d, 1n+d, a => b => {==}, a => er => ih2(d, a, hrc2, er), b => er => ih3(1n+d, b, hrc3, er), eb)
    case 10n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 10, et)
      +hrc2 = view.rc.c2(f, m, c, d, d, 10, hb, eg, {==}, {==}, view.nat.add_0(d), hr)
      +hrc3 = view.rc.c3(f, m, c, d, d, 10, hb, eg, {==}, {==}, view.nat.add_0(d), hr)
      view.mk2.shift(a => b => Bk.Term.Tup{q, a, b},
        Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), d),
        Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, k)), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), Nat.add(d, k)),
        t, k, d, d, d, a => b => {==}, a => er => ih2(d, a, hrc2, er), b => er => ih3(d, b, hrc3, er), eb)
    case 11n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 11, et)
      +hrc2 = view.rc.c2(f, m, c, d, d, 11, hb, eg, {==}, {==}, view.nat.add_0(d), hr)
      view.mk1.shift(a => Bk.Term.Prj{a},
        Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, k)),
        t, k, d, d, a => {==}, a => er => ih2(d, a, hrc2, er), eb)
    case 12n:
      view.enu.shift(U32.is_le(c, Hp.Cx.im(x)), Hp.V.img.at(Hp.Cx.img(x), c), t, k, d, eb)
    case 13n:
      view.lab.shift(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), t, k, d, eb)
    case 14n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 14, et)
      +hrc3 = view.rc.c3(f, m, c, d, d, 14, hb, eg, {==}, {==}, view.nat.add_0(d), hr)
      +hrc4 = view.rc.c4(f, m, c, d, d, 14, hb, eg, {==}, {==}, view.nat.add_0(d), hr)
      view.mat.shift(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)),
        Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), d), Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), d),
        Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), Nat.add(d, k)), Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), Nat.add(d, k)),
        t, k, d, a => er => ih3(d, a, hrc3, er), b => er => ih4(d, b, hrc4, er), eb)
    case 15n:
      %view.maybe.inj(Bk.Term, Bk.Term.Efq{}, t, eb) :
        {Some{Bk.Term.Efq{}} == Some{El.Term.shift(_, k, d)} : Maybe<&2, Bk.Term>}
      {==}
    case 16n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 16, et)
      +hrc2 = view.rc.c2(f, m, c, d, d, 16, hb, eg, {==}, {==}, view.nat.add_0(d), hr)
      +hrc3 = view.rc.c3(f, m, c, d, d, 16, hb, eg, {==}, {==}, view.nat.add_0(d), hr)
      +hrc4 = view.rc.c4(f, m, c, d, d, 16, hb, eg, {==}, {==}, view.nat.add_0(d), hr)
      view.mk3.shift(a => b => u => Bk.Term.Eql{a, b, u},
        Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), d), Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), d),
        Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, k)), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), Nat.add(d, k)), Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), Nat.add(d, k)),
        t, k, d, d, d, d, a => b => u => {==}, a => er => ih2(d, a, hrc2, er), b => er => ih3(d, b, hrc3, er), u => er => ih4(d, u, hrc4, er), eb)
    case 17n:
      %view.maybe.inj(Bk.Term, Bk.Term.Rfl{}, t, eb) :
        {Some{Bk.Term.Rfl{}} == Some{El.Term.shift(_, k, d)} : Maybe<&2, Bk.Term>}
      {==}
    case 18n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 18, et)
      +hrc2 = view.rc.c2(f, m, c, d, d, 18, hb, eg, {==}, {==}, view.nat.add_0(d), hr)
      +hrc3 = view.rc.c3(f, m, c, d, 2n+d, 18, hb, eg, {==}, {==}, view.nat.add_2(d), hr)
      +hrc4 = view.rc.c4(f, m, c, d, d, 18, hb, eg, {==}, {==}, view.nat.add_0(d), hr)
      view.mk3.shift(a => b => u => Bk.Term.Rwt{a, b, u},
        Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), 2n+d), Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), d),
        Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, k)), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), 2n+Nat.add(d, k)), Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), Nat.add(d, k)),
        t, k, d, d, 2n+d, d, a => b => u => {==}, a => er => ih2(d, a, hrc2, er), b => er => ih3(2n+d, b, hrc3, er), u => er => ih4(d, u, hrc4, er), eb)
    case 19n+p:
      view.maybe.absurd(Bk.Term, {None{} == Some{El.Term.shift(t, k, d)} : Maybe<&2, Bk.Term>}, t, eb)

def view.deeper.leaf(t: Bk.Term, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +k: Nat, +f: Nat,
  +etg: {Hp.Tg(m, c) == Hp.V.tag(t) : U32},
  +hr: {Hp.V.rc(1n+f, m, c, d) == True{} : Bool},
  +hl: {Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), d, t) == True{} : Bool}) ->
  {Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Nat.add(d, k), El.Term.shift(t, k, d)) == True{} : Bool}:
  match t:
    case Bk.Term.Var{+i}:
      +rv = view.rc.var(f, m, c, d, etg, hr)
      K.bool.case(U32.is_zero(Hp.Fv(m, c)),
        {Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Nat.add(d, k), El.Term.shift(Bk.Term.Var{i}, k, d)) == True{} : Bool},
        hz =>
          +eid = K.nat.is_eq_ok(i, d, (%hz : {Bool.pick(Bool, _, Nat.is_eq(i, d), Nat.is_eq(i, U32.to_nat(Hp.Fd(2n, m, c)))) == True{} : Bool}; hl))
          %Equal.sym(Bool, U32.is_zero(Hp.Fv(m, c)), True{}, hz) :
            {Bool.pick(Bool, _, Nat.is_eq(El.Term.shift.at(Nat.is_lt(i, d), i, k), Nat.add(d, k)),
              Nat.is_eq(El.Term.shift.at(Nat.is_lt(i, d), i, k), U32.to_nat(Hp.Fd(2n, m, c)))) == True{} : Bool}
          %Equal.sym(Nat, i, d, eid) : {Nat.is_eq(El.Term.shift.at(Nat.is_lt(_, d), _, k), Nat.add(d, k)) == True{} : Bool}
          %Equal.sym(Bool, Nat.is_lt(d, d), False{}, view.nat.lt_self(d)) : {Nat.is_eq(El.Term.shift.at(_, d, k), Nat.add(d, k)) == True{} : Bool}
          K.nat.is_eq_refl(Nat.add(d, k)),
        hnz =>
          +eif = K.nat.is_eq_ok(i, U32.to_nat(Hp.Fd(2n, m, c)),
            (%hnz : {Bool.pick(Bool, _, Nat.is_eq(i, d), Nat.is_eq(i, U32.to_nat(Hp.Fd(2n, m, c)))) == True{} : Bool}; hl))
          %Equal.sym(Bool, U32.is_zero(Hp.Fv(m, c)), False{}, hnz) :
            {Bool.pick(Bool, _, Nat.is_eq(El.Term.shift.at(Nat.is_lt(i, d), i, k), Nat.add(d, k)),
              Nat.is_eq(El.Term.shift.at(Nat.is_lt(i, d), i, k), U32.to_nat(Hp.Fd(2n, m, c)))) == True{} : Bool}
          %Equal.sym(Nat, i, U32.to_nat(Hp.Fd(2n, m, c)), eif) :
            {Nat.is_eq(El.Term.shift.at(Nat.is_lt(_, d), _, k), U32.to_nat(Hp.Fd(2n, m, c))) == True{} : Bool}
          %Equal.sym(Bool, Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d), True{},
            (%hnz : {Bool.or(_, Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d)) == True{} : Bool}; rv)) :
            {Nat.is_eq(El.Term.shift.at(_, U32.to_nat(Hp.Fd(2n, m, c)), k), U32.to_nat(Hp.Fd(2n, m, c))) == True{} : Bool}
          K.nat.is_eq_refl(U32.to_nat(Hp.Fd(2n, m, c))))
    case Bk.Term.Ref{nm}:
      hl
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{nm}:
      hl
    case Bk.Term.Mat{nm, _, _}:
      hl
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def Hp.view.deeper(g, x, m, c, d, k, t, hr, e):
  match g:
    case 0n:
      view.maybe.absurd(Bk.Term, {Hp.V.tm(0n, x, m, c, Nat.add(d, k)) == Some{El.Term.shift(t, k, d)} : Maybe<&2, Bk.Term>}, t, e)
    case 1n+f:
      +rb = Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
        a => Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), a),
        a => Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), a),
        a => Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), a))
      +hz = view.keep.zero(U32.is_zero(c), rb, x, m, c, d, t, e)
      +eb = view.keep.build(U32.is_zero(c), rb, x, m, c, d, t, e)
      +hc = view.keep.chk(U32.is_zero(c), rb, x, m, c, d, t, e)
      +hb = view.chk.build_f(x, m, c, d, t, hc)
      +esb = view.deeper.build(U32.to_nat(Hp.Tg(m, c)), f, x, m, c, d, k, Hp.V.quan(Hp.Qn(m, c)), t, {==}, hb, hr,
        d0 => u => hr0 => e0 => Hp.view.deeper(f, x, m, Hp.Fd(2n, m, c), d0, k, u, hr0, e0),
        d0 => u => hr0 => e0 => Hp.view.deeper(f, x, m, Hp.Fd(3n, m, c), d0, k, u, hr0, e0),
        d0 => u => hr0 => e0 => Hp.view.deeper(f, x, m, Hp.Fd(4n, m, c), d0, k, u, hr0, e0), eb)
      +hl0 = K.bool.and_r(
        Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
          (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) && Hp.V.q.ok(Hp.Qn(m, c), t),
        Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), d, t), view.chk.c12345(x, m, c, d, t, hc))
      +hl2 = view.deeper.leaf(t, x, m, c, d, k, f, Hp.view.tag(1n+f, x, m, c, d, t, e), hr, hl0)
      +hc2 = view.chk.map(x, m, c, d, Nat.add(d, k), t, El.Term.shift(t, k, d), hc,
        view.data_shift(t, k, d), view.vals_shift(Hp.Cx.ds(x), t, k, d), view.q_ok_shift(Hp.Qn(m, c), t, k, d), hl2)
      view.keep.of(U32.is_zero(c),
        Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, Nat.add(d, k), Hp.V.quan(Hp.Qn(m, c)),
          a => Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), a),
          a => Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), a),
          a => Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), a)),
        x, m, c, Nat.add(d, k), El.Term.shift(t, k, d), hz, esb, hc2)

# view.canon helpers and law
# --------------------------

def view.mk1.canon(k: Bk.Term -> Bk.Term, r: Maybe<&2, Bk.Term>, +t: Bk.Term, +d: Nat, +d1: Nat,
  hc: @a: Bk.Term -> {C.Canon.term(k(a), d) == k(C.Canon.term(a, d1)) : Bk.Term},
  ih: @a: Bk.Term -> {r == Some{a} : Maybe<&2, Bk.Term>} -> {C.Canon.term(a, d1) == a : Bk.Term},
  +e: {Hp.V.mk1(k, r) == Some{t} : Maybe<&2, Bk.Term>}) -> {C.Canon.term(t, d) == t : Bk.Term}:
  match r:
    case Some{+a}:
      %view.maybe.inj(Bk.Term, k(a), t, e) : {C.Canon.term(_, d) == _ : Bk.Term}
      Equal.trans(Bk.Term, C.Canon.term(k(a), d), k(C.Canon.term(a, d1)), k(a), hc(a),
        Equal.cong(Bk.Term, Bk.Term, z => k(z), C.Canon.term(a, d1), a, ih(a, {==})))
    case None{}:
      view.maybe.absurd(Bk.Term, {C.Canon.term(t, d) == t : Bk.Term}, t, e)

def view.mk2.canon(k: Bk.Term -> Bk.Term -> Bk.Term, r1: Maybe<&2, Bk.Term>, r2: Maybe<&2, Bk.Term>,
  +t: Bk.Term, +d: Nat, +d1: Nat, +d2: Nat,
  hc: @a: Bk.Term -> @b: Bk.Term -> {C.Canon.term(k(a, b), d) == k(C.Canon.term(a, d1), C.Canon.term(b, d2)) : Bk.Term},
  ih1: @a: Bk.Term -> {r1 == Some{a} : Maybe<&2, Bk.Term>} -> {C.Canon.term(a, d1) == a : Bk.Term},
  ih2: @b: Bk.Term -> {r2 == Some{b} : Maybe<&2, Bk.Term>} -> {C.Canon.term(b, d2) == b : Bk.Term},
  +e: {Hp.V.mk2(k, r1, r2) == Some{t} : Maybe<&2, Bk.Term>}) -> {C.Canon.term(t, d) == t : Bk.Term}:
  match r1 r2:
    case Some{+a} Some{+b}:
      %view.maybe.inj(Bk.Term, k(a, b), t, e) : {C.Canon.term(_, d) == _ : Bk.Term}
      %Equal.sym(Bk.Term, C.Canon.term(k(a, b), d), k(C.Canon.term(a, d1), C.Canon.term(b, d2)), hc(a, b)) : {_ == k(a, b) : Bk.Term}
      %Equal.sym(Bk.Term, C.Canon.term(a, d1), a, ih1(a, {==})) : {k(_, C.Canon.term(b, d2)) == k(a, b) : Bk.Term}
      %Equal.sym(Bk.Term, C.Canon.term(b, d2), b, ih2(b, {==})) : {k(a, _) == k(a, b) : Bk.Term}
      {==}
    case Some{_} None{}:
      view.maybe.absurd(Bk.Term, {C.Canon.term(t, d) == t : Bk.Term}, t, e)
    case None{} _:
      view.maybe.absurd(Bk.Term, {C.Canon.term(t, d) == t : Bk.Term}, t, e)

def view.mk3.canon(k: Bk.Term -> Bk.Term -> Bk.Term -> Bk.Term, r1: Maybe<&2, Bk.Term>, r2: Maybe<&2, Bk.Term>, r3: Maybe<&2, Bk.Term>,
  +t: Bk.Term, +d: Nat, +d1: Nat, +d2: Nat, +d3: Nat,
  hc: @a: Bk.Term -> @b: Bk.Term -> @c: Bk.Term -> {C.Canon.term(k(a, b, c), d) == k(C.Canon.term(a, d1), C.Canon.term(b, d2), C.Canon.term(c, d3)) : Bk.Term},
  ih1: @a: Bk.Term -> {r1 == Some{a} : Maybe<&2, Bk.Term>} -> {C.Canon.term(a, d1) == a : Bk.Term},
  ih2: @b: Bk.Term -> {r2 == Some{b} : Maybe<&2, Bk.Term>} -> {C.Canon.term(b, d2) == b : Bk.Term},
  ih3: @c: Bk.Term -> {r3 == Some{c} : Maybe<&2, Bk.Term>} -> {C.Canon.term(c, d3) == c : Bk.Term},
  +e: {Hp.V.mk3(k, r1, r2, r3) == Some{t} : Maybe<&2, Bk.Term>}) -> {C.Canon.term(t, d) == t : Bk.Term}:
  match r1 r2 r3:
    case Some{+a} Some{+b} Some{+c}:
      %view.maybe.inj(Bk.Term, k(a, b, c), t, e) : {C.Canon.term(_, d) == _ : Bk.Term}
      %Equal.sym(Bk.Term, C.Canon.term(k(a, b, c), d), k(C.Canon.term(a, d1), C.Canon.term(b, d2), C.Canon.term(c, d3)), hc(a, b, c)) : {_ == k(a, b, c) : Bk.Term}
      %Equal.sym(Bk.Term, C.Canon.term(a, d1), a, ih1(a, {==})) : {k(_, C.Canon.term(b, d2), C.Canon.term(c, d3)) == k(a, b, c) : Bk.Term}
      %Equal.sym(Bk.Term, C.Canon.term(b, d2), b, ih2(b, {==})) : {k(a, _, C.Canon.term(c, d3)) == k(a, b, c) : Bk.Term}
      %Equal.sym(Bk.Term, C.Canon.term(c, d3), c, ih3(c, {==})) : {k(a, b, _) == k(a, b, c) : Bk.Term}
      {==}
    case Some{_} Some{_} None{}:
      view.maybe.absurd(Bk.Term, {C.Canon.term(t, d) == t : Bk.Term}, t, e)
    case Some{_} None{} _:
      view.maybe.absurd(Bk.Term, {C.Canon.term(t, d) == t : Bk.Term}, t, e)
    case None{} _ _:
      view.maybe.absurd(Bk.Term, {C.Canon.term(t, d) == t : Bk.Term}, t, e)

def view.mat.canon(nm: Maybe<&2, List<&2, Word(8n)>>, r1: Maybe<&2, Bk.Term>, r2: Maybe<&2, Bk.Term>, +t: Bk.Term, +d: Nat,
  ih1: @a: Bk.Term -> {r1 == Some{a} : Maybe<&2, Bk.Term>} -> {C.Canon.term(a, d) == a : Bk.Term},
  ih2: @b: Bk.Term -> {r2 == Some{b} : Maybe<&2, Bk.Term>} -> {C.Canon.term(b, d) == b : Bk.Term},
  +e: {Hp.V.mat(nm, r1, r2) == Some{t} : Maybe<&2, Bk.Term>}) -> {C.Canon.term(t, d) == t : Bk.Term}:
  match nm r1 r2:
    case Some{+j} Some{+a} Some{+b}:
      %view.maybe.inj(Bk.Term, Bk.Term.Mat{j, a, b}, t, e) : {C.Canon.term(_, d) == _ : Bk.Term}
      %Equal.sym(Bk.Term, C.Canon.term(a, d), a, ih1(a, {==})) : {Bk.Term.Mat{j, _, C.Canon.term(b, d)} == Bk.Term.Mat{j, a, b} : Bk.Term}
      %Equal.sym(Bk.Term, C.Canon.term(b, d), b, ih2(b, {==})) : {Bk.Term.Mat{j, a, _} == Bk.Term.Mat{j, a, b} : Bk.Term}
      {==}
    case Some{_} Some{_} None{}:
      view.maybe.absurd(Bk.Term, {C.Canon.term(t, d) == t : Bk.Term}, t, e)
    case Some{_} None{} _:
      view.maybe.absurd(Bk.Term, {C.Canon.term(t, d) == t : Bk.Term}, t, e)
    case None{} _ _:
      view.maybe.absurd(Bk.Term, {C.Canon.term(t, d) == t : Bk.Term}, t, e)

def view.ref.canon(+inside: Bool, +r: Maybe<&2, Bk.Term>, +t: Bk.Term, +d: Nat,
  +e: {Hp.V.ref(inside, r) == Some{t} : Maybe<&2, Bk.Term>}) -> {C.Canon.term(t, d) == t : Bk.Term}:
  view.ref.elim(inside, r, t, {C.Canon.term(t, d) == t : Bk.Term}, e, nm => et => (%et : {C.Canon.term(_, d) == _ : Bk.Term}; {==}))

def view.enu.canon(+inside: Bool, +r: Maybe<&2, Bk.Term>, +t: Bk.Term, +d: Nat,
  +e: {Hp.V.enu(inside, r) == Some{t} : Maybe<&2, Bk.Term>}) -> {C.Canon.term(t, d) == t : Bk.Term}:
  view.enu.elim(inside, r, t, {C.Canon.term(t, d) == t : Bk.Term}, e, ks => et => (%et : {C.Canon.term(_, d) == _ : Bk.Term}; {==}))

def view.lab.canon(nm: Maybe<&2, List<&2, Word(8n)>>, +t: Bk.Term, +d: Nat,
  +e: {Hp.V.lab(nm) == Some{t} : Maybe<&2, Bk.Term>}) -> {C.Canon.term(t, d) == t : Bk.Term}:
  match nm:
    case Some{+k}:
      %view.maybe.inj(Bk.Term, Bk.Term.Lab{k}, t, e) : {C.Canon.term(_, d) == _ : Bk.Term}
      {==}
    case None{}:
      view.maybe.absurd(Bk.Term, {C.Canon.term(t, d) == t : Bk.Term}, t, e)

def view.canon.build(tag: Nat, +f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +q: Bk.Quan, +t: Bk.Term,
  +et: {U32.to_nat(Hp.Tg(m, c)) == tag : Nat},
  +hb: {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool},
  +hr: {Hp.V.rc(1n+f, m, c, d) == True{} : Bool},
  ih2: @d0: Nat -> @u: Bk.Term -> {Hp.V.rc(f, m, Hp.Fd(2n, m, c), d0) == True{} : Bool} ->
    {Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d0) == Some{u} : Maybe<&2, Bk.Term>} -> {C.Canon.term(u, d0) == u : Bk.Term},
  ih3: @d0: Nat -> @u: Bk.Term -> {Hp.V.rc(f, m, Hp.Fd(3n, m, c), d0) == True{} : Bool} ->
    {Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), d0) == Some{u} : Maybe<&2, Bk.Term>} -> {C.Canon.term(u, d0) == u : Bk.Term},
  ih4: @d0: Nat -> @u: Bk.Term -> {Hp.V.rc(f, m, Hp.Fd(4n, m, c), d0) == True{} : Bool} ->
    {Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), d0) == Some{u} : Maybe<&2, Bk.Term>} -> {C.Canon.term(u, d0) == u : Bk.Term},
  +eb: {Hp.V.build(tag, x, m, c, d, q, e2 => Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), e2),
    e3 => Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), e3), e4 => Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), e4)) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {C.Canon.term(t, d) == t : Bk.Term}:
  match tag:
    case 0n:
      +rv = view.rc.var(f, m, c, d, view.u32.to_nat_inj(Hp.Tg(m, c), 0, et), hr)
      K.bool.case(U32.is_zero(Hp.Fv(m, c)), {C.Canon.term(t, d) == t : Bk.Term},
        hz =>
          +et0 = view.maybe.inj(Bk.Term, Bk.Term.Var{d}, t,
            (%hz : {Some{Bk.Term.Var{Bool.pick(Nat, _, d, U32.to_nat(Hp.Fd(2n, m, c)))}} == Some{t} : Maybe<&2, Bk.Term>}; eb))
          %et0 : {C.Canon.term(_, d) == _ : Bk.Term}
          %Equal.sym(Bool, Nat.is_lt(d, d), False{}, view.nat.lt_self(d)) : {Bk.Term.Var{C.Canon.var(_, d, d)} == Bk.Term.Var{d} : Bk.Term}
          {==},
        hnz =>
          +et0 = view.maybe.inj(Bk.Term, Bk.Term.Var{U32.to_nat(Hp.Fd(2n, m, c))}, t,
            (%hnz : {Some{Bk.Term.Var{Bool.pick(Nat, _, d, U32.to_nat(Hp.Fd(2n, m, c)))}} == Some{t} : Maybe<&2, Bk.Term>}; eb))
          %et0 : {C.Canon.term(_, d) == _ : Bk.Term}
          %Equal.sym(Bool, Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d), True{},
            (%hnz : {Bool.or(_, Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d)) == True{} : Bool}; rv)) :
            {Bk.Term.Var{C.Canon.var(_, U32.to_nat(Hp.Fd(2n, m, c)), d)} == Bk.Term.Var{U32.to_nat(Hp.Fd(2n, m, c))} : Bk.Term}
          {==})
    case 1n:
      view.ref.canon(U32.is_le(c, Hp.Cx.im(x)), Hp.V.img.at(Hp.Cx.img(x), c), t, d, eb)
    case 2n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 2, et)
      +hrc2 = view.rc.c2(f, m, c, d, d, 2, hb, eg, {==}, {==}, view.nat.add_0(d), hr)
      +hrc3 = view.rc.c3(f, m, c, d, d, 2, hb, eg, {==}, {==}, view.nat.add_0(d), hr)
      view.mk2.canon(a => b => Bk.Term.Ann{a, b}, Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), d),
        t, d, d, d, a => b => {==}, a => er => ih2(d, a, hrc2, er), b => er => ih3(d, b, hrc3, er), eb)
    case 3n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 3, et)
      +hrc2 = view.rc.c2(f, m, c, d, d, 3, hb, eg, {==}, {==}, view.nat.add_0(d), hr)
      +hrc3 = view.rc.c3(f, m, c, d, 1n+d, 3, hb, eg, {==}, {==}, view.nat.add_1(d), hr)
      view.mk2.canon(a => b => Bk.Term.Let{q, a, b}, Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), 1n+d),
        t, d, d, 1n+d, a => b => {==}, a => er => ih2(d, a, hrc2, er), b => er => ih3(1n+d, b, hrc3, er), eb)
    case 4n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 4, et)
      +hrc2 = view.rc.c2(f, m, c, d, d, 4, hb, eg, {==}, {==}, view.nat.add_0(d), hr)
      view.mk1.canon(a => Bk.Term.Typ{a}, Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d),
        t, d, d, a => {==}, a => er => ih2(d, a, hrc2, er), eb)
    case 5n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 5, et)
      +hrc2 = view.rc.c2(f, m, c, d, d, 5, hb, eg, {==}, {==}, view.nat.add_0(d), hr)
      +hrc3 = view.rc.c3(f, m, c, d, d, 5, hb, eg, {==}, {==}, view.nat.add_0(d), hr)
      view.mk2.canon(a => b => Bk.Term.Min{a, b}, Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), d),
        t, d, d, d, a => b => {==}, a => er => ih2(d, a, hrc2, er), b => er => ih3(d, b, hrc3, er), eb)
    case 6n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 6, et)
      +hrc2 = view.rc.c2(f, m, c, d, d, 6, hb, eg, {==}, {==}, view.nat.add_0(d), hr)
      +hrc3 = view.rc.c3(f, m, c, d, 1n+d, 6, hb, eg, {==}, {==}, view.nat.add_1(d), hr)
      view.mk2.canon(a => b => Bk.Term.All{q, a, b}, Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), 1n+d),
        t, d, d, 1n+d, a => b => {==}, a => er => ih2(d, a, hrc2, er), b => er => ih3(1n+d, b, hrc3, er), eb)
    case 7n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 7, et)
      +hrc2 = view.rc.c2(f, m, c, d, 1n+d, 7, hb, eg, {==}, {==}, view.nat.add_1(d), hr)
      view.mk1.canon(a => Bk.Term.Lam{q, a}, Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), 1n+d),
        t, d, 1n+d, a => {==}, a => er => ih2(1n+d, a, hrc2, er), eb)
    case 8n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 8, et)
      +hrc2 = view.rc.c2(f, m, c, d, d, 8, hb, eg, {==}, {==}, view.nat.add_0(d), hr)
      +hrc3 = view.rc.c3(f, m, c, d, d, 8, hb, eg, {==}, {==}, view.nat.add_0(d), hr)
      view.mk2.canon(a => b => Bk.Term.App{q, a, b}, Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), d),
        t, d, d, d, a => b => {==}, a => er => ih2(d, a, hrc2, er), b => er => ih3(d, b, hrc3, er), eb)
    case 9n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 9, et)
      +hrc2 = view.rc.c2(f, m, c, d, d, 9, hb, eg, {==}, {==}, view.nat.add_0(d), hr)
      +hrc3 = view.rc.c3(f, m, c, d, 1n+d, 9, hb, eg, {==}, {==}, view.nat.add_1(d), hr)
      view.mk2.canon(a => b => Bk.Term.Sig{q, a, b}, Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), 1n+d),
        t, d, d, 1n+d, a => b => {==}, a => er => ih2(d, a, hrc2, er), b => er => ih3(1n+d, b, hrc3, er), eb)
    case 10n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 10, et)
      +hrc2 = view.rc.c2(f, m, c, d, d, 10, hb, eg, {==}, {==}, view.nat.add_0(d), hr)
      +hrc3 = view.rc.c3(f, m, c, d, d, 10, hb, eg, {==}, {==}, view.nat.add_0(d), hr)
      view.mk2.canon(a => b => Bk.Term.Tup{q, a, b}, Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), d),
        t, d, d, d, a => b => {==}, a => er => ih2(d, a, hrc2, er), b => er => ih3(d, b, hrc3, er), eb)
    case 11n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 11, et)
      +hrc2 = view.rc.c2(f, m, c, d, d, 11, hb, eg, {==}, {==}, view.nat.add_0(d), hr)
      view.mk1.canon(a => Bk.Term.Prj{a}, Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d),
        t, d, d, a => {==}, a => er => ih2(d, a, hrc2, er), eb)
    case 12n:
      view.enu.canon(U32.is_le(c, Hp.Cx.im(x)), Hp.V.img.at(Hp.Cx.img(x), c), t, d, eb)
    case 13n:
      view.lab.canon(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), t, d, eb)
    case 14n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 14, et)
      +hrc3 = view.rc.c3(f, m, c, d, d, 14, hb, eg, {==}, {==}, view.nat.add_0(d), hr)
      +hrc4 = view.rc.c4(f, m, c, d, d, 14, hb, eg, {==}, {==}, view.nat.add_0(d), hr)
      view.mat.canon(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), d), Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), d),
        t, d, a => er => ih3(d, a, hrc3, er), b => er => ih4(d, b, hrc4, er), eb)
    case 15n:
      %view.maybe.inj(Bk.Term, Bk.Term.Efq{}, t, eb) : {C.Canon.term(_, d) == _ : Bk.Term}
      {==}
    case 16n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 16, et)
      +hrc2 = view.rc.c2(f, m, c, d, d, 16, hb, eg, {==}, {==}, view.nat.add_0(d), hr)
      +hrc3 = view.rc.c3(f, m, c, d, d, 16, hb, eg, {==}, {==}, view.nat.add_0(d), hr)
      +hrc4 = view.rc.c4(f, m, c, d, d, 16, hb, eg, {==}, {==}, view.nat.add_0(d), hr)
      view.mk3.canon(a => b => u => Bk.Term.Eql{a, b, u},
        Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), d), Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), d),
        t, d, d, d, d, a => b => u => {==}, a => er => ih2(d, a, hrc2, er), b => er => ih3(d, b, hrc3, er), u => er => ih4(d, u, hrc4, er), eb)
    case 17n:
      %view.maybe.inj(Bk.Term, Bk.Term.Rfl{}, t, eb) : {C.Canon.term(_, d) == _ : Bk.Term}
      {==}
    case 18n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 18, et)
      +hrc2 = view.rc.c2(f, m, c, d, d, 18, hb, eg, {==}, {==}, view.nat.add_0(d), hr)
      +hrc3 = view.rc.c3(f, m, c, d, 2n+d, 18, hb, eg, {==}, {==}, view.nat.add_2(d), hr)
      +hrc4 = view.rc.c4(f, m, c, d, d, 18, hb, eg, {==}, {==}, view.nat.add_0(d), hr)
      view.mk3.canon(a => b => u => Bk.Term.Rwt{a, b, u},
        Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), 2n+d), Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), d),
        t, d, d, 2n+d, d, a => b => u => {==}, a => er => ih2(d, a, hrc2, er), b => er => ih3(2n+d, b, hrc3, er), u => er => ih4(d, u, hrc4, er), eb)
    case 19n+p:
      view.maybe.absurd(Bk.Term, {C.Canon.term(t, d) == t : Bk.Term}, t, eb)

def view.canon.eq(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +hr: {Hp.V.rc(g, m, c, d) == True{} : Bool}, +e: {Hp.V.tm(g, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {C.Canon.term(t, d) == t : Bk.Term}:
  match g:
    case 0n:
      view.maybe.absurd(Bk.Term, {C.Canon.term(t, d) == t : Bk.Term}, t, e)
    case 1n+f:
      +rb = Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
        a => Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), a),
        a => Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), a),
        a => Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), a))
      +eb = view.keep.build(U32.is_zero(c), rb, x, m, c, d, t, e)
      +hc = view.keep.chk(U32.is_zero(c), rb, x, m, c, d, t, e)
      view.canon.build(U32.to_nat(Hp.Tg(m, c)), f, x, m, c, d, Hp.V.quan(Hp.Qn(m, c)), t, {==},
        view.chk.build_f(x, m, c, d, t, hc), hr,
        d0 => u => hr0 => e0 => view.canon.eq(f, x, m, Hp.Fd(2n, m, c), d0, u, hr0, e0),
        d0 => u => hr0 => e0 => view.canon.eq(f, x, m, Hp.Fd(3n, m, c), d0, u, hr0, e0),
        d0 => u => hr0 => e0 => view.canon.eq(f, x, m, Hp.Fd(4n, m, c), d0, u, hr0, e0), eb)

def Hp.view.canon(g, x, m, c, d, t, hr, e):
  %Equal.sym(Bk.Term, C.Canon.term(t, d), t, view.canon.eq(g, x, m, c, d, t, hr, e)) : {C.Term.is_eq(_, t) == True{} : Bool}
  C.term.is_eq_refl(t)

# view.closed helpers and law
# ---------------------------

def view.mk1.closed(k: Bk.Term -> Bk.Term, r: Maybe<&2, Bk.Term>, +t: Bk.Term, +d: Nat, +d1: Nat,
  hc: @a: Bk.Term -> {C.Term.closed(k(a), d) == C.Term.closed(a, d1) : Bool},
  ih: @a: Bk.Term -> {r == Some{a} : Maybe<&2, Bk.Term>} -> {C.Term.closed(a, d1) == True{} : Bool},
  +e: {Hp.V.mk1(k, r) == Some{t} : Maybe<&2, Bk.Term>}) -> {C.Term.closed(t, d) == True{} : Bool}:
  match r:
    case Some{+a}:
      %view.maybe.inj(Bk.Term, k(a), t, e) : {C.Term.closed(_, d) == True{} : Bool}
      Equal.trans(Bool, C.Term.closed(k(a), d), C.Term.closed(a, d1), True{}, hc(a), ih(a, {==}))
    case None{}:
      view.maybe.absurd(Bk.Term, {C.Term.closed(t, d) == True{} : Bool}, t, e)

def view.mk2.closed(k: Bk.Term -> Bk.Term -> Bk.Term, r1: Maybe<&2, Bk.Term>, r2: Maybe<&2, Bk.Term>,
  +t: Bk.Term, +d: Nat, +d1: Nat, +d2: Nat,
  hc: @a: Bk.Term -> @b: Bk.Term -> {C.Term.closed(k(a, b), d) == (C.Term.closed(a, d1) && C.Term.closed(b, d2)) : Bool},
  ih1: @a: Bk.Term -> {r1 == Some{a} : Maybe<&2, Bk.Term>} -> {C.Term.closed(a, d1) == True{} : Bool},
  ih2: @b: Bk.Term -> {r2 == Some{b} : Maybe<&2, Bk.Term>} -> {C.Term.closed(b, d2) == True{} : Bool},
  +e: {Hp.V.mk2(k, r1, r2) == Some{t} : Maybe<&2, Bk.Term>}) -> {C.Term.closed(t, d) == True{} : Bool}:
  match r1 r2:
    case Some{+a} Some{+b}:
      %view.maybe.inj(Bk.Term, k(a, b), t, e) : {C.Term.closed(_, d) == True{} : Bool}
      Equal.trans(Bool, C.Term.closed(k(a, b), d), C.Term.closed(a, d1) && C.Term.closed(b, d2), True{}, hc(a, b),
        K.bool.and_i(C.Term.closed(a, d1), C.Term.closed(b, d2), ih1(a, {==}), ih2(b, {==})))
    case Some{_} None{}:
      view.maybe.absurd(Bk.Term, {C.Term.closed(t, d) == True{} : Bool}, t, e)
    case None{} _:
      view.maybe.absurd(Bk.Term, {C.Term.closed(t, d) == True{} : Bool}, t, e)

def view.mk3.closed(k: Bk.Term -> Bk.Term -> Bk.Term -> Bk.Term, r1: Maybe<&2, Bk.Term>, r2: Maybe<&2, Bk.Term>, r3: Maybe<&2, Bk.Term>,
  +t: Bk.Term, +d: Nat, +d1: Nat, +d2: Nat, +d3: Nat,
  hc: @a: Bk.Term -> @b: Bk.Term -> @c: Bk.Term -> {C.Term.closed(k(a, b, c), d) == (C.Term.closed(a, d1) && C.Term.closed(b, d2) && C.Term.closed(c, d3)) : Bool},
  ih1: @a: Bk.Term -> {r1 == Some{a} : Maybe<&2, Bk.Term>} -> {C.Term.closed(a, d1) == True{} : Bool},
  ih2: @b: Bk.Term -> {r2 == Some{b} : Maybe<&2, Bk.Term>} -> {C.Term.closed(b, d2) == True{} : Bool},
  ih3: @c: Bk.Term -> {r3 == Some{c} : Maybe<&2, Bk.Term>} -> {C.Term.closed(c, d3) == True{} : Bool},
  +e: {Hp.V.mk3(k, r1, r2, r3) == Some{t} : Maybe<&2, Bk.Term>}) -> {C.Term.closed(t, d) == True{} : Bool}:
  match r1 r2 r3:
    case Some{+a} Some{+b} Some{+c}:
      %view.maybe.inj(Bk.Term, k(a, b, c), t, e) : {C.Term.closed(_, d) == True{} : Bool}
      Equal.trans(Bool, C.Term.closed(k(a, b, c), d), C.Term.closed(a, d1) && C.Term.closed(b, d2) && C.Term.closed(c, d3), True{}, hc(a, b, c),
        view.bool.and3_i(C.Term.closed(a, d1), C.Term.closed(b, d2), C.Term.closed(c, d3), ih1(a, {==}), ih2(b, {==}), ih3(c, {==})))
    case Some{_} Some{_} None{}:
      view.maybe.absurd(Bk.Term, {C.Term.closed(t, d) == True{} : Bool}, t, e)
    case Some{_} None{} _:
      view.maybe.absurd(Bk.Term, {C.Term.closed(t, d) == True{} : Bool}, t, e)
    case None{} _ _:
      view.maybe.absurd(Bk.Term, {C.Term.closed(t, d) == True{} : Bool}, t, e)

def view.mat.closed(nm: Maybe<&2, List<&2, Word(8n)>>, r1: Maybe<&2, Bk.Term>, r2: Maybe<&2, Bk.Term>, +t: Bk.Term, +d: Nat,
  ih1: @a: Bk.Term -> {r1 == Some{a} : Maybe<&2, Bk.Term>} -> {C.Term.closed(a, d) == True{} : Bool},
  ih2: @b: Bk.Term -> {r2 == Some{b} : Maybe<&2, Bk.Term>} -> {C.Term.closed(b, d) == True{} : Bool},
  +e: {Hp.V.mat(nm, r1, r2) == Some{t} : Maybe<&2, Bk.Term>}) -> {C.Term.closed(t, d) == True{} : Bool}:
  match nm r1 r2:
    case Some{+j} Some{+a} Some{+b}:
      %view.maybe.inj(Bk.Term, Bk.Term.Mat{j, a, b}, t, e) : {C.Term.closed(_, d) == True{} : Bool}
      K.bool.and_i(C.Term.closed(a, d), C.Term.closed(b, d), ih1(a, {==}), ih2(b, {==}))
    case Some{_} Some{_} None{}:
      view.maybe.absurd(Bk.Term, {C.Term.closed(t, d) == True{} : Bool}, t, e)
    case Some{_} None{} _:
      view.maybe.absurd(Bk.Term, {C.Term.closed(t, d) == True{} : Bool}, t, e)
    case None{} _ _:
      view.maybe.absurd(Bk.Term, {C.Term.closed(t, d) == True{} : Bool}, t, e)

def view.ref.closed(+inside: Bool, +r: Maybe<&2, Bk.Term>, +t: Bk.Term, +d: Nat,
  +e: {Hp.V.ref(inside, r) == Some{t} : Maybe<&2, Bk.Term>}) -> {C.Term.closed(t, d) == True{} : Bool}:
  view.ref.elim(inside, r, t, {C.Term.closed(t, d) == True{} : Bool}, e, nm => et => (%et : {C.Term.closed(_, d) == True{} : Bool}; {==}))

def view.enu.closed(+inside: Bool, +r: Maybe<&2, Bk.Term>, +t: Bk.Term, +d: Nat,
  +e: {Hp.V.enu(inside, r) == Some{t} : Maybe<&2, Bk.Term>}) -> {C.Term.closed(t, d) == True{} : Bool}:
  view.enu.elim(inside, r, t, {C.Term.closed(t, d) == True{} : Bool}, e, ks => et => (%et : {C.Term.closed(_, d) == True{} : Bool}; {==}))

def view.lab.closed(nm: Maybe<&2, List<&2, Word(8n)>>, +t: Bk.Term, +d: Nat,
  +e: {Hp.V.lab(nm) == Some{t} : Maybe<&2, Bk.Term>}) -> {C.Term.closed(t, d) == True{} : Bool}:
  match nm:
    case Some{+k}:
      %view.maybe.inj(Bk.Term, Bk.Term.Lab{k}, t, e) : {C.Term.closed(_, d) == True{} : Bool}
      {==}
    case None{}:
      view.maybe.absurd(Bk.Term, {C.Term.closed(t, d) == True{} : Bool}, t, e)

def view.closed.build(tag: Nat, +f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +k: Nat, +q: Bk.Quan, +t: Bk.Term,
  +et: {U32.to_nat(Hp.Tg(m, c)) == tag : Nat},
  +hb: {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool},
  +hs: {Hp.Fl(m, c, Mc.F.static()) == True{} : Bool},
  +hst: {Hp.V.st.ok(m, c) == True{} : Bool},
  +hr: {Hp.V.rc(1n+f, m, c, k) == True{} : Bool},
  ih2: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 1)) == False{} : Bool} -> @d0: Nat -> @k0: Nat -> @u: Bk.Term ->
    {Hp.V.rc(f, m, Hp.Fd(2n, m, c), k0) == True{} : Bool} ->
    {Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d0) == Some{u} : Maybe<&2, Bk.Term>} -> {C.Term.closed(u, k0) == True{} : Bool},
  ih3: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 2)) == False{} : Bool} -> @d0: Nat -> @k0: Nat -> @u: Bk.Term ->
    {Hp.V.rc(f, m, Hp.Fd(3n, m, c), k0) == True{} : Bool} ->
    {Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), d0) == Some{u} : Maybe<&2, Bk.Term>} -> {C.Term.closed(u, k0) == True{} : Bool},
  ih4: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 4)) == False{} : Bool} -> @d0: Nat -> @k0: Nat -> @u: Bk.Term ->
    {Hp.V.rc(f, m, Hp.Fd(4n, m, c), k0) == True{} : Bool} ->
    {Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), d0) == Some{u} : Maybe<&2, Bk.Term>} -> {C.Term.closed(u, k0) == True{} : Bool},
  +eb: {Hp.V.build(tag, x, m, c, d, q, e2 => Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), e2),
    e3 => Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), e3), e4 => Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), e4)) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {C.Term.closed(t, k) == True{} : Bool}:
  match tag:
    case 0n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 0, et)
      +hnz = view.st.no_poison(m, c, hs, hst, eg)
      +rv = view.rc.var(f, m, c, k, eg, hr)
      +et0 = view.maybe.inj(Bk.Term, Bk.Term.Var{U32.to_nat(Hp.Fd(2n, m, c))}, t,
        (%hnz : {Some{Bk.Term.Var{Bool.pick(Nat, _, d, U32.to_nat(Hp.Fd(2n, m, c)))}} == Some{t} : Maybe<&2, Bk.Term>}; eb))
      %et0 : {C.Term.closed(_, k) == True{} : Bool}
      (%hnz : {Bool.or(_, Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), k)) == True{} : Bool}; rv)
    case 1n:
      view.ref.closed(U32.is_le(c, Hp.Cx.im(x)), Hp.V.img.at(Hp.Cx.img(x), c), t, k, eb)
    case 2n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 2, et)
      +h1 = view.bit_ok(Hp.Tg(m, c), 2, 1, eg, {==})
      +h2 = view.bit_ok(Hp.Tg(m, c), 2, 2, eg, {==})
      +hrc2 = view.rc.c2(f, m, c, k, k, 2, hb, eg, {==}, {==}, view.nat.add_0(k), hr)
      +hrc3 = view.rc.c3(f, m, c, k, k, 2, hb, eg, {==}, {==}, view.nat.add_0(k), hr)
      view.mk2.closed(a => b => Bk.Term.Ann{a, b}, Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), d),
        t, k, k, k, a => b => {==}, a => er => ih2(h1, d, k, a, hrc2, er), b => er => ih3(h2, d, k, b, hrc3, er), eb)
    case 3n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 3, et)
      +h1 = view.bit_ok(Hp.Tg(m, c), 3, 1, eg, {==})
      +h2 = view.bit_ok(Hp.Tg(m, c), 3, 2, eg, {==})
      +hrc2 = view.rc.c2(f, m, c, k, k, 3, hb, eg, {==}, {==}, view.nat.add_0(k), hr)
      +hrc3 = view.rc.c3(f, m, c, k, 1n+k, 3, hb, eg, {==}, {==}, view.nat.add_1(k), hr)
      view.mk2.closed(a => b => Bk.Term.Let{q, a, b}, Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), 1n+d),
        t, k, k, 1n+k, a => b => {==}, a => er => ih2(h1, d, k, a, hrc2, er), b => er => ih3(h2, 1n+d, 1n+k, b, hrc3, er), eb)
    case 4n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 4, et)
      +h1 = view.bit_ok(Hp.Tg(m, c), 4, 1, eg, {==})
      +hrc2 = view.rc.c2(f, m, c, k, k, 4, hb, eg, {==}, {==}, view.nat.add_0(k), hr)
      view.mk1.closed(a => Bk.Term.Typ{a}, Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d),
        t, k, k, a => {==}, a => er => ih2(h1, d, k, a, hrc2, er), eb)
    case 5n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 5, et)
      +h1 = view.bit_ok(Hp.Tg(m, c), 5, 1, eg, {==})
      +h2 = view.bit_ok(Hp.Tg(m, c), 5, 2, eg, {==})
      +hrc2 = view.rc.c2(f, m, c, k, k, 5, hb, eg, {==}, {==}, view.nat.add_0(k), hr)
      +hrc3 = view.rc.c3(f, m, c, k, k, 5, hb, eg, {==}, {==}, view.nat.add_0(k), hr)
      view.mk2.closed(a => b => Bk.Term.Min{a, b}, Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), d),
        t, k, k, k, a => b => {==}, a => er => ih2(h1, d, k, a, hrc2, er), b => er => ih3(h2, d, k, b, hrc3, er), eb)
    case 6n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 6, et)
      +h1 = view.bit_ok(Hp.Tg(m, c), 6, 1, eg, {==})
      +h2 = view.bit_ok(Hp.Tg(m, c), 6, 2, eg, {==})
      +hrc2 = view.rc.c2(f, m, c, k, k, 6, hb, eg, {==}, {==}, view.nat.add_0(k), hr)
      +hrc3 = view.rc.c3(f, m, c, k, 1n+k, 6, hb, eg, {==}, {==}, view.nat.add_1(k), hr)
      view.mk2.closed(a => b => Bk.Term.All{q, a, b}, Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), 1n+d),
        t, k, k, 1n+k, a => b => {==}, a => er => ih2(h1, d, k, a, hrc2, er), b => er => ih3(h2, 1n+d, 1n+k, b, hrc3, er), eb)
    case 7n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 7, et)
      +h1 = view.bit_ok(Hp.Tg(m, c), 7, 1, eg, {==})
      +hrc2 = view.rc.c2(f, m, c, k, 1n+k, 7, hb, eg, {==}, {==}, view.nat.add_1(k), hr)
      view.mk1.closed(a => Bk.Term.Lam{q, a}, Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), 1n+d),
        t, k, 1n+k, a => {==}, a => er => ih2(h1, 1n+d, 1n+k, a, hrc2, er), eb)
    case 8n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 8, et)
      +h1 = view.bit_ok(Hp.Tg(m, c), 8, 1, eg, {==})
      +h2 = view.bit_ok(Hp.Tg(m, c), 8, 2, eg, {==})
      +hrc2 = view.rc.c2(f, m, c, k, k, 8, hb, eg, {==}, {==}, view.nat.add_0(k), hr)
      +hrc3 = view.rc.c3(f, m, c, k, k, 8, hb, eg, {==}, {==}, view.nat.add_0(k), hr)
      view.mk2.closed(a => b => Bk.Term.App{q, a, b}, Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), d),
        t, k, k, k, a => b => {==}, a => er => ih2(h1, d, k, a, hrc2, er), b => er => ih3(h2, d, k, b, hrc3, er), eb)
    case 9n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 9, et)
      +h1 = view.bit_ok(Hp.Tg(m, c), 9, 1, eg, {==})
      +h2 = view.bit_ok(Hp.Tg(m, c), 9, 2, eg, {==})
      +hrc2 = view.rc.c2(f, m, c, k, k, 9, hb, eg, {==}, {==}, view.nat.add_0(k), hr)
      +hrc3 = view.rc.c3(f, m, c, k, 1n+k, 9, hb, eg, {==}, {==}, view.nat.add_1(k), hr)
      view.mk2.closed(a => b => Bk.Term.Sig{q, a, b}, Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), 1n+d),
        t, k, k, 1n+k, a => b => {==}, a => er => ih2(h1, d, k, a, hrc2, er), b => er => ih3(h2, 1n+d, 1n+k, b, hrc3, er), eb)
    case 10n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 10, et)
      +h1 = view.bit_ok(Hp.Tg(m, c), 10, 1, eg, {==})
      +h2 = view.bit_ok(Hp.Tg(m, c), 10, 2, eg, {==})
      +hrc2 = view.rc.c2(f, m, c, k, k, 10, hb, eg, {==}, {==}, view.nat.add_0(k), hr)
      +hrc3 = view.rc.c3(f, m, c, k, k, 10, hb, eg, {==}, {==}, view.nat.add_0(k), hr)
      view.mk2.closed(a => b => Bk.Term.Tup{q, a, b}, Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), d),
        t, k, k, k, a => b => {==}, a => er => ih2(h1, d, k, a, hrc2, er), b => er => ih3(h2, d, k, b, hrc3, er), eb)
    case 11n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 11, et)
      +h1 = view.bit_ok(Hp.Tg(m, c), 11, 1, eg, {==})
      +hrc2 = view.rc.c2(f, m, c, k, k, 11, hb, eg, {==}, {==}, view.nat.add_0(k), hr)
      view.mk1.closed(a => Bk.Term.Prj{a}, Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d),
        t, k, k, a => {==}, a => er => ih2(h1, d, k, a, hrc2, er), eb)
    case 12n:
      view.enu.closed(U32.is_le(c, Hp.Cx.im(x)), Hp.V.img.at(Hp.Cx.img(x), c), t, k, eb)
    case 13n:
      view.lab.closed(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), t, k, eb)
    case 14n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 14, et)
      +h2 = view.bit_ok(Hp.Tg(m, c), 14, 2, eg, {==})
      +h4 = view.bit_ok(Hp.Tg(m, c), 14, 4, eg, {==})
      +hrc3 = view.rc.c3(f, m, c, k, k, 14, hb, eg, {==}, {==}, view.nat.add_0(k), hr)
      +hrc4 = view.rc.c4(f, m, c, k, k, 14, hb, eg, {==}, {==}, view.nat.add_0(k), hr)
      view.mat.closed(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), d), Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), d),
        t, k, a => er => ih3(h2, d, k, a, hrc3, er), b => er => ih4(h4, d, k, b, hrc4, er), eb)
    case 15n:
      %view.maybe.inj(Bk.Term, Bk.Term.Efq{}, t, eb) : {C.Term.closed(_, k) == True{} : Bool}
      {==}
    case 16n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 16, et)
      +h1 = view.bit_ok(Hp.Tg(m, c), 16, 1, eg, {==})
      +h2 = view.bit_ok(Hp.Tg(m, c), 16, 2, eg, {==})
      +h4 = view.bit_ok(Hp.Tg(m, c), 16, 4, eg, {==})
      +hrc2 = view.rc.c2(f, m, c, k, k, 16, hb, eg, {==}, {==}, view.nat.add_0(k), hr)
      +hrc3 = view.rc.c3(f, m, c, k, k, 16, hb, eg, {==}, {==}, view.nat.add_0(k), hr)
      +hrc4 = view.rc.c4(f, m, c, k, k, 16, hb, eg, {==}, {==}, view.nat.add_0(k), hr)
      view.mk3.closed(a => b => u => Bk.Term.Eql{a, b, u},
        Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), d), Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), d),
        t, k, k, k, k, a => b => u => {==}, a => er => ih2(h1, d, k, a, hrc2, er), b => er => ih3(h2, d, k, b, hrc3, er), u => er => ih4(h4, d, k, u, hrc4, er), eb)
    case 17n:
      %view.maybe.inj(Bk.Term, Bk.Term.Rfl{}, t, eb) : {C.Term.closed(_, k) == True{} : Bool}
      {==}
    case 18n:
      +eg = view.u32.to_nat_inj(Hp.Tg(m, c), 18, et)
      +h1 = view.bit_ok(Hp.Tg(m, c), 18, 1, eg, {==})
      +h2 = view.bit_ok(Hp.Tg(m, c), 18, 2, eg, {==})
      +h4 = view.bit_ok(Hp.Tg(m, c), 18, 4, eg, {==})
      +hrc2 = view.rc.c2(f, m, c, k, k, 18, hb, eg, {==}, {==}, view.nat.add_0(k), hr)
      +hrc3 = view.rc.c3(f, m, c, k, 2n+k, 18, hb, eg, {==}, {==}, view.nat.add_2(k), hr)
      +hrc4 = view.rc.c4(f, m, c, k, k, 18, hb, eg, {==}, {==}, view.nat.add_0(k), hr)
      view.mk3.closed(a => b => u => Bk.Term.Rwt{a, b, u},
        Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), 2n+d), Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), d),
        t, k, k, 2n+k, k, a => b => u => {==}, a => er => ih2(h1, d, k, a, hrc2, er), b => er => ih3(h2, 2n+d, 2n+k, b, hrc3, er), u => er => ih4(h4, d, k, u, hrc4, er), eb)
    case 19n+p:
      view.maybe.absurd(Bk.Term, {C.Term.closed(t, k) == True{} : Bool}, t, eb)

def Hp.view.closed(g, x, m, c, d, k, t, hs, hr, e):
  match g:
    case 0n:
      view.maybe.absurd(Bk.Term, {C.Term.closed(t, k) == True{} : Bool}, t, e)
    case 1n+f:
      +rb = Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
        a => Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), a),
        a => Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), a),
        a => Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), a))
      +eb = view.keep.build(U32.is_zero(c), rb, x, m, c, d, t, e)
      +hc = view.keep.chk(U32.is_zero(c), rb, x, m, c, d, t, e)
      +hb = view.chk.build_f(x, m, c, d, t, hc)
      +hst = view.chk.st(x, m, c, d, t, hc)
      +emk = view.mask.no_build(m, c, hb)
      +mk = Hp.V.mask(m, c)
      +hall = view.st.all(m, c, hs, hst)
      +hall2 = view.all_static.opt_t(U32.and(mk, 1), Hp.Fd(2n, m, c),
        Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(mk, 4), Hp.Fd(4n, m, c), [])), m, hall)
      +hall3 = view.all_static.opt_t(U32.and(mk, 2), Hp.Fd(3n, m, c),
        Hp.V.opt(U32.and(mk, 4), Hp.Fd(4n, m, c), []), m, hall2)
      view.closed.build(U32.to_nat(Hp.Tg(m, c)), f, x, m, c, d, k, Hp.V.quan(Hp.Qn(m, c)), t, {==}, hb, hs, hst, hr,
        h1 => d0 => k0 => u => hr0 => e0 => Hp.view.closed(f, x, m, Hp.Fd(2n, m, c), d0, k0, u,
          view.all_static.opt_h(U32.and(mk, 1), Hp.Fd(2n, m, c),
            Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(mk, 4), Hp.Fd(4n, m, c), [])), m,
            (%Equal.sym(U32, mk, Hs.Tbl.mask(Hp.Tg(m, c)), emk) : {U32.is_zero(U32.and(_, 1)) == False{} : Bool}; h1), hall), hr0, e0),
        h1 => d0 => k0 => u => hr0 => e0 => Hp.view.closed(f, x, m, Hp.Fd(3n, m, c), d0, k0, u,
          view.all_static.opt_h(U32.and(mk, 2), Hp.Fd(3n, m, c),
            Hp.V.opt(U32.and(mk, 4), Hp.Fd(4n, m, c), []), m,
            (%Equal.sym(U32, mk, Hs.Tbl.mask(Hp.Tg(m, c)), emk) : {U32.is_zero(U32.and(_, 2)) == False{} : Bool}; h1), hall2), hr0, e0),
        h1 => d0 => k0 => u => hr0 => e0 => Hp.view.closed(f, x, m, Hp.Fd(4n, m, c), d0, k0, u,
          view.all_static.opt_h(U32.and(mk, 4), Hp.Fd(4n, m, c), [], m,
            (%Equal.sym(U32, mk, Hs.Tbl.mask(Hp.Tg(m, c)), emk) : {U32.is_zero(U32.and(_, 4)) == False{} : Bool}; h1), hall3), hr0, e0), eb)

# view.rc_fv helpers and law
# --------------------------

def view.nat.le_from_T(a: Nat, b: Nat, h: N.Le(a, b)) -> {Nat.is_le(a, b) == True{} : Bool}:
  K.bool.case(Nat.is_le(a, b), {Nat.is_le(a, b) == True{} : Bool},
    ht => ht,
    hf => Empty.absurd({Nat.is_le(a, b) == True{} : Bool}, (%hf : N.T(_); h)))

def view.nat.le_to_T(a: Nat, b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> N.Le(a, b):
  N.toT(Nat.is_le(a, b), h)

def view.nat.le_succ_lt(a: Nat, b: Nat, +h: {Nat.is_le(1n+a, b) == True{} : Bool}) -> {Nat.is_lt(a, b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      K.bool.ff({Nat.is_lt(0n, 0n) == True{} : Bool}, h)
    case 0n 1n+q:
      {==}
    case 1n+p 0n:
      K.bool.ff({Nat.is_lt(1n+p, 0n) == True{} : Bool}, h)
    case 1n+p 1n+q:
      view.nat.le_succ_lt(p, q, h)

def view.nat.le_double_cancel(a: Nat, b: Nat, h: N.Le(Nat.double(a), Nat.double(b))) -> N.Le(a, b):
  match a b:
    case 0n _:
      N.le_zero(b)
    case 1n+p 0n:
      Empty.absurd(N.Le(1n+p, 0n), h)
    case 1n+p 1n+q:
      view.nat.le_double_cancel(p, q, h)

def view.nat.le_double_succ_cancel(a: Nat, b: Nat, h: N.Le(1n+Nat.double(a), Nat.double(b))) -> N.Le(1n+a, b):
  match a b:
    case 0n 0n:
      Empty.absurd(N.Le(1n, 0n), h)
    case 0n 1n+q:
      N.le_zero(q)
    case 1n+p 0n:
      Empty.absurd(N.Le(2n+p, 0n), h)
    case 1n+p 1n+q:
      view.nat.le_double_succ_cancel(p, q, h)

def view.nat.le_D_cancel(+k: Nat, +a: Nat, +b: Nat, h: N.Le(N.D(k, a), N.D(k, b))) -> N.Le(a, b):
  match k:
    case 0n:
      h
    case 1n+p:
      view.nat.le_D_cancel(p, a, b, view.nat.le_double_cancel(N.D(p, a), N.D(p, b), h))

def view.nat.le_D_cancel_lt(+k: Nat, +a: Nat, +b: Nat, h: N.Le(1n+N.D(k, a), N.D(k, b))) -> N.Le(1n+a, b):
  match k:
    case 0n:
      h
    case 1n+p:
      view.nat.le_D_cancel_lt(p, a, b, view.nat.le_double_succ_cancel(N.D(p, a), N.D(p, b), h))

def view.nat.le_add_r_weak(+a: Nat, +b: Nat) -> {Nat.is_le(a, Nat.add(b, a)) == True{} : Bool}:
  match b:
    case 0n:
      view.nat.le_refl(a)
    case 1n+p:
      view.nat.le_from_T(a, 1n+Nat.add(p, a), N.le_succ(a, Nat.add(p, a), view.nat.le_to_T(a, Nat.add(p, a), view.nat.le_add_r_weak(a, p))))

def view.word.to_nat_lt(+n: Nat, w: Word(n)) -> N.Le(1n+Word.to_nat(n, w), N.D(n, 1n)):
  match n:
    case 0n:
      match w:
        case WNil{}:
          Unit{}
    case 1n+p:
      match w:
        case WCon{False{}, +t}:
          N.lt_dd(Word.to_nat(p, t), N.D(p, 1n), view.word.to_nat_lt(p, t))
        case WCon{True{}, +t}:
          N.double_mono(1n+Word.to_nat(p, t), N.D(p, 1n), view.word.to_nat_lt(p, t))

def view.word.shr_pad_nat(+n: Nat, w: Word(n)) -> {Word.to_nat(1n+n, Word.shr.pad(n, w)) == Word.to_nat(n, w) : Nat}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+p:
      match w:
        case WCon{False{}, +t}:
          Equal.cong(Nat, Nat, z => Nat.double(z), Word.to_nat(1n+p, Word.shr.pad(p, t)), Word.to_nat(p, t), view.word.shr_pad_nat(p, t))
        case WCon{True{}, +t}:
          Equal.cong(Nat, Nat, z => 1n+Nat.double(z), Word.to_nat(1n+p, Word.shr.pad(p, t)), Word.to_nat(p, t), view.word.shr_pad_nat(p, t))

def view.word.shr_double_le(+n: Nat, w: Word(n)) -> N.Le(Nat.double(Word.to_nat(n, Word.shr(n, w))), Word.to_nat(n, w)):
  match n:
    case 0n:
      match w:
        case WNil{}:
          Unit{}
    case 1n+p:
      match w:
        case WCon{False{}, +t}:
          %Equal.sym(Nat, Word.to_nat(1n+p, Word.shr.pad(p, t)), Word.to_nat(p, t), view.word.shr_pad_nat(p, t)) :
            N.Le(Nat.double(_), Nat.double(Word.to_nat(p, t)))
          N.le_refl(Nat.double(Word.to_nat(p, t)))
        case WCon{True{}, +t}:
          %Equal.sym(Nat, Word.to_nat(1n+p, Word.shr.pad(p, t)), Word.to_nat(p, t), view.word.shr_pad_nat(p, t)) :
            N.Le(Nat.double(_), 1n+Nat.double(Word.to_nat(p, t)))
          N.le_succ(Nat.double(Word.to_nat(p, t)), Nat.double(Word.to_nat(p, t)), N.le_refl(Nat.double(Word.to_nat(p, t))))

def view.u32.shr_double_le(u: U32) -> N.Le(Nat.double(U32.to_nat(U32.shr(u))), U32.to_nat(u)):
  match u:
    case U32{w}:
      view.word.shr_double_le(32n, w)

def view.nat.double_D(+k: Nat, +x: Nat) -> {Nat.double(N.D(k, x)) == N.D(k, Nat.double(x)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => Nat.double(z), Nat.double(N.D(p, x)), N.D(p, Nat.double(x)), view.nat.double_D(p, x))

def view.nat.D_mono(+k: Nat, +a: Nat, +b: Nat, h: N.Le(a, b)) -> N.Le(N.D(k, a), N.D(k, b)):
  match k:
    case 0n:
      h
    case 1n+p:
      N.double_mono(N.D(p, a), N.D(p, b), view.nat.D_mono(p, a, b, h))

def view.u32.shrn_D_le(+k: Nat, +u: U32) -> N.Le(N.D(k, U32.to_nat(U32.shrn(u, k))), U32.to_nat(u)):
  match k:
    case 0n:
      N.le_refl(U32.to_nat(u))
    case 1n+p:
      +s = U32.shrn(u, p)
      +h1 = N.le_rw_l(N.D(p, Nat.double(U32.to_nat(U32.shr(s)))), Nat.double(N.D(p, U32.to_nat(U32.shr(s)))),
        N.D(p, U32.to_nat(s)), Equal.sym(Nat, Nat.double(N.D(p, U32.to_nat(U32.shr(s)))), N.D(p, Nat.double(U32.to_nat(U32.shr(s)))),
          view.nat.double_D(p, U32.to_nat(U32.shr(s)))),
        view.nat.D_mono(p, Nat.double(U32.to_nat(U32.shr(s))), U32.to_nat(s), view.u32.shr_double_le(s)))
      N.le_trans(Nat.double(N.D(p, U32.to_nat(U32.shr(s)))), N.D(p, U32.to_nat(s)), U32.to_nat(u),
        h1, view.u32.shrn_D_le(p, u))

def view.u32.rel_lt.go(c: Cmp, +x: Nat, +y: Nat, h: N.Rel(c, x, y), e: N.T(Cmp.is_lt(c))) -> N.Le(1n+x, y):
  match c:
    case LT{}:
      h
    case EQ{}:
      Empty.absurd(N.Le(1n+x, y), e)
    case GT{}:
      Empty.absurd(N.Le(1n+x, y), e)

def view.u32.lt_to_nat(+a: U32, +b: U32, +h: {U32.is_lt(a, b) == True{} : Bool}) -> N.Le(1n+U32.to_nat(a), U32.to_nat(b)):
  view.u32.rel_lt.go(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), N.toT(U32.is_lt(a, b), h))

def view.u32.le_to_nat(+a: U32, +b: U32, +h: {U32.is_le(a, b) == True{} : Bool}) -> N.Le(U32.to_nat(a), U32.to_nat(b)):
  N.rel_le(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), N.toT(U32.is_le(a, b), h))

def view.u32.of_nat_lt.go(c: Cmp, +a: U32, +b: U32, +ec: {U32.cmp(a, b) == c : Cmp},
  rel: N.Rel(c, U32.to_nat(a), U32.to_nat(b)), h: N.Le(1n+U32.to_nat(a), U32.to_nat(b))) ->
  {U32.is_lt(a, b) == True{} : Bool}:
  match c:
    case LT{}:
      Equal.cong(Cmp, Bool, z => Cmp.is_lt(z), U32.cmp(a, b), LT{}, ec)
    case EQ{}:
      Empty.absurd({U32.is_lt(a, b) == True{} : Bool},
        N.not_succ_le(U32.to_nat(a), (%Equal.sym(Nat, U32.to_nat(a), U32.to_nat(b), rel) : N.Le(1n+U32.to_nat(a), _); h)))
    case GT{}:
      Empty.absurd({U32.is_lt(a, b) == True{} : Bool},
        N.not_succ_le(U32.to_nat(a), N.le_trans(1n+U32.to_nat(a), U32.to_nat(b), U32.to_nat(a), h, N.weaken(U32.to_nat(b), U32.to_nat(a), rel))))

def view.u32.of_nat_lt(+a: U32, +b: U32, h: N.Le(1n+U32.to_nat(a), U32.to_nat(b))) -> {U32.is_lt(a, b) == True{} : Bool}:
  view.u32.of_nat_lt.go(U32.cmp(a, b), a, b, {==}, N.U32.rel(a, b), h)

def view.u32.of_nat_le.go(c: Cmp, +a: U32, +b: U32, +ec: {U32.cmp(a, b) == c : Cmp},
  rel: N.Rel(c, U32.to_nat(a), U32.to_nat(b)), h: N.Le(U32.to_nat(a), U32.to_nat(b))) ->
  {U32.is_le(a, b) == True{} : Bool}:
  match c:
    case LT{}:
      Equal.cong(Cmp, Bool, z => Cmp.is_le(z), U32.cmp(a, b), LT{}, ec)
    case EQ{}:
      Equal.cong(Cmp, Bool, z => Cmp.is_le(z), U32.cmp(a, b), EQ{}, ec)
    case GT{}:
      Empty.absurd({U32.is_le(a, b) == True{} : Bool},
        N.not_succ_le(U32.to_nat(b), N.le_trans(1n+U32.to_nat(b), U32.to_nat(a), U32.to_nat(b), rel, h)))

def view.u32.of_nat_le(+a: U32, +b: U32, h: N.Le(U32.to_nat(a), U32.to_nat(b))) -> {U32.is_le(a, b) == True{} : Bool}:
  view.u32.of_nat_le.go(U32.cmp(a, b), a, b, {==}, N.U32.rel(a, b), h)

def view.lit_524287() -> {524287 == U32{N.ones(32n, 19n)} : U32}:
  {==}

def view.val_524287() -> {1n+U32.to_nat(524287) == N.D(19n, 1n) : Nat}:
  %Equal.sym(U32, 524287, U32{N.ones(32n, 19n)}, view.lit_524287()) : {1n+U32.to_nat(_) == N.D(19n, 1n) : Nat}
  %Equal.sym(Nat, U32.to_nat(U32{N.ones(32n, 19n)}), Word.to_nat(32n, N.ones(32n, 19n)), N.u32_to_nat(N.ones(32n, 19n))) : {1n+_ == N.D(19n, 1n) : Nat}
  N.ones_val(32n, 19n, Unit{})

def view.nat.le_succ_both(-a: Nat, -b: Nat, h: N.Le(a, b)) -> N.Le(1n+a, 1n+b):
  h

def view.nat.le_succ_drop(-a: Nat, -b: Nat, h: N.Le(1n+a, 1n+b)) -> N.Le(a, b):
  h

def view.u32.to_nat_lt32(u: U32) -> N.Le(1n+U32.to_nat(u), N.D(32n, 1n)):
  match u:
    case U32{+w}:
      N.le_rw_l(1n+Word.to_nat(32n, w), 1n+U32.to_nat(U32{w}), N.D(32n, 1n),
        Equal.cong(Nat, Nat, z => 1n+z, Word.to_nat(32n, w), U32.to_nat(U32{w}),
          Equal.sym(Nat, U32.to_nat(U32{w}), Word.to_nat(32n, w), N.u32_to_nat(w))),
        view.word.to_nat_lt(32n, w))

def view.u32.shrn13_le(+w: U32) -> {U32.is_le(U32.shrn(w, 13n), 524287) == True{} : Bool}:
  +s = U32.to_nat(U32.shrn(w, 13n))
  +h1 = view.nat.le_succ_both(N.D(13n, s), U32.to_nat(w), view.u32.shrn_D_le(13n, w))
  +hw = N.le_trans(1n+N.D(13n, s), 1n+U32.to_nat(w), N.D(32n, 1n), h1, view.u32.to_nat_lt32(w))
  +hd = N.le_rw_r(1n+N.D(13n, s), N.D(32n, 1n), N.D(13n, N.D(19n, 1n)),
    Equal.sym(Nat, N.D(13n, N.D(19n, 1n)), N.D(32n, 1n), N.D_add(13n, 19n, 32n, 1n, {==})), hw)
  +hc = view.nat.le_D_cancel_lt(13n, s, N.D(19n, 1n), hd)
  +hl = N.le_rw_r(1n+s, N.D(19n, 1n), 1n+U32.to_nat(524287),
    Equal.sym(Nat, 1n+U32.to_nat(524287), N.D(19n, 1n), view.val_524287()), hc)
  view.u32.of_nat_le(U32.shrn(w, 13n), 524287, view.nat.le_succ_drop(s, U32.to_nat(524287), hl))

def view.u32.not_lt_le.go(c: Cmp, +a: U32, +b: U32, +ec: {U32.cmp(a, b) == c : Cmp},
  rel: N.Rel(c, U32.to_nat(a), U32.to_nat(b)), +hf: {U32.is_lt(a, b) == False{} : Bool}) -> N.Le(U32.to_nat(b), U32.to_nat(a)):
  match c:
    case LT{}:
      K.bool.tf(N.Le(U32.to_nat(b), U32.to_nat(a)),
        Equal.trans(Bool, True{}, Cmp.is_lt(U32.cmp(a, b)), False{},
          Equal.sym(Bool, Cmp.is_lt(U32.cmp(a, b)), True{}, Equal.cong(Cmp, Bool, z => Cmp.is_lt(z), U32.cmp(a, b), LT{}, ec)), hf))
    case EQ{}:
      N.le_rw_r(U32.to_nat(b), U32.to_nat(b), U32.to_nat(a), Equal.sym(Nat, U32.to_nat(a), U32.to_nat(b), rel), N.le_refl(U32.to_nat(b)))
    case GT{}:
      N.weaken(U32.to_nat(b), U32.to_nat(a), rel)

def view.u32.not_lt_le(+a: U32, +b: U32, +hf: {U32.is_lt(a, b) == False{} : Bool}) -> N.Le(U32.to_nat(b), U32.to_nat(a)):
  view.u32.not_lt_le.go(U32.cmp(a, b), a, b, {==}, N.U32.rel(a, b), hf)

def view.u32.max_le_l(+a: U32, +b: U32) -> {U32.is_le(a, U32.max(a, b)) == True{} : Bool}:
  match a b:
    case U32{+x} U32{+y}:
      K.bool.case(U32.is_lt(U32{x}, U32{y}),
        {U32.is_le(U32{x}, Bool.pick(U32, U32.is_lt(U32{x}, U32{y}), U32{y}, U32{x})) == True{} : Bool},
        ht =>
          %Equal.sym(Bool, U32.is_lt(U32{x}, U32{y}), True{}, ht) :
            {U32.is_le(U32{x}, Bool.pick(U32, _, U32{y}, U32{x})) == True{} : Bool}
          view.u32.of_nat_le(U32{x}, U32{y}, N.weaken(U32.to_nat(U32{x}), U32.to_nat(U32{y}), view.u32.lt_to_nat(U32{x}, U32{y}, ht))),
        hf =>
          %Equal.sym(Bool, U32.is_lt(U32{x}, U32{y}), False{}, hf) :
            {U32.is_le(U32{x}, Bool.pick(U32, _, U32{y}, U32{x})) == True{} : Bool}
          view.u32.of_nat_le(U32{x}, U32{x}, N.le_refl(U32.to_nat(U32{x}))))

def view.u32.max_le_r(+a: U32, +b: U32) -> {U32.is_le(b, U32.max(a, b)) == True{} : Bool}:
  match a b:
    case U32{+x} U32{+y}:
      K.bool.case(U32.is_lt(U32{x}, U32{y}),
        {U32.is_le(U32{y}, Bool.pick(U32, U32.is_lt(U32{x}, U32{y}), U32{y}, U32{x})) == True{} : Bool},
        ht =>
          %Equal.sym(Bool, U32.is_lt(U32{x}, U32{y}), True{}, ht) :
            {U32.is_le(U32{y}, Bool.pick(U32, _, U32{y}, U32{x})) == True{} : Bool}
          view.u32.of_nat_le(U32{y}, U32{y}, N.le_refl(U32.to_nat(U32{y}))),
        hf =>
          %Equal.sym(Bool, U32.is_lt(U32{x}, U32{y}), False{}, hf) :
            {U32.is_le(U32{y}, Bool.pick(U32, _, U32{y}, U32{x})) == True{} : Bool}
          view.u32.of_nat_le(U32{y}, U32{x}, view.u32.not_lt_le(U32{x}, U32{y}, hf)))

def view.u32.not_gt_le.go(c: Cmp, +a: U32, +b: U32, +ec: {U32.cmp(a, b) == c : Cmp},
  rel: N.Rel(c, U32.to_nat(a), U32.to_nat(b)), +hf: {U32.is_gt(a, b) == False{} : Bool}) -> N.Le(U32.to_nat(a), U32.to_nat(b)):
  match c:
    case LT{}:
      N.weaken(U32.to_nat(a), U32.to_nat(b), rel)
    case EQ{}:
      N.le_rw_r(U32.to_nat(a), U32.to_nat(a), U32.to_nat(b), rel, N.le_refl(U32.to_nat(a)))
    case GT{}:
      K.bool.tf(N.Le(U32.to_nat(a), U32.to_nat(b)),
        Equal.trans(Bool, True{}, Cmp.is_gt(U32.cmp(a, b)), False{},
          Equal.sym(Bool, Cmp.is_gt(U32.cmp(a, b)), True{}, Equal.cong(Cmp, Bool, z => Cmp.is_gt(z), U32.cmp(a, b), GT{}, ec)), hf))

def view.u32.not_gt_le(+a: U32, +b: U32, +hf: {U32.is_gt(a, b) == False{} : Bool}) -> N.Le(U32.to_nat(a), U32.to_nat(b)):
  view.u32.not_gt_le.go(U32.cmp(a, b), a, b, {==}, N.U32.rel(a, b), hf)

def view.u32.gt_to_nat.go(c: Cmp, +x: Nat, +y: Nat, h: N.Rel(c, x, y), e: N.T(Cmp.is_gt(c))) -> N.Le(1n+y, x):
  match c:
    case LT{}:
      Empty.absurd(N.Le(1n+y, x), e)
    case EQ{}:
      Empty.absurd(N.Le(1n+y, x), e)
    case GT{}:
      h

def view.u32.gt_to_nat(+a: U32, +b: U32, +h: {U32.is_gt(a, b) == True{} : Bool}) -> N.Le(1n+U32.to_nat(b), U32.to_nat(a)):
  view.u32.gt_to_nat.go(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), N.toT(U32.is_gt(a, b), h))

def view.u32.le_ne_lt.go(c: Cmp, +a: U32, +b: U32, +ec: {U32.cmp(a, b) == c : Cmp},
  +hle: {U32.is_le(a, b) == True{} : Bool}, +hne: {U32.is_eq(a, b) == False{} : Bool}) -> {U32.is_lt(a, b) == True{} : Bool}:
  match c:
    case LT{}:
      Equal.cong(Cmp, Bool, z => Cmp.is_lt(z), U32.cmp(a, b), LT{}, ec)
    case EQ{}:
      K.bool.tf({U32.is_lt(a, b) == True{} : Bool},
        Equal.trans(Bool, True{}, Cmp.is_eq(U32.cmp(a, b)), False{},
          Equal.sym(Bool, Cmp.is_eq(U32.cmp(a, b)), True{}, Equal.cong(Cmp, Bool, z => Cmp.is_eq(z), U32.cmp(a, b), EQ{}, ec)), hne))
    case GT{}:
      K.bool.ff({U32.is_lt(a, b) == True{} : Bool},
        Equal.trans(Bool, False{}, Cmp.is_le(U32.cmp(a, b)), True{},
          Equal.sym(Bool, Cmp.is_le(U32.cmp(a, b)), False{}, Equal.cong(Cmp, Bool, z => Cmp.is_le(z), U32.cmp(a, b), GT{}, ec)), hle))

def view.u32.le_ne_lt(+a: U32, +b: U32, +hle: {U32.is_le(a, b) == True{} : Bool}, +hne: {U32.is_eq(a, b) == False{} : Bool}) ->
  {U32.is_lt(a, b) == True{} : Bool}:
  view.u32.le_ne_lt.go(U32.cmp(a, b), a, b, {==}, hle, hne)

def view.word.inc_exact(+n: Nat, w: Word(n), h: N.Le(2n+Word.to_nat(n, w), N.D(n, 1n))) ->
  {Word.to_nat(n, Word.inc(n, w)) == 1n+Word.to_nat(n, w) : Nat}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          Empty.absurd({0n == 1n : Nat}, h)
    case 1n+p:
      match w:
        case WCon{False{}, +t}:
          {==}
        case WCon{True{}, +t}:
          +ht2 = view.nat.le_double_succ_cancel(1n+Word.to_nat(p, t), N.D(p, 1n), h)
          %Equal.sym(Nat, Word.to_nat(p, Word.inc(p, t)), 1n+Word.to_nat(p, t), view.word.inc_exact(p, t, ht2)) :
            {Nat.double(_) == 2n+Nat.double(Word.to_nat(p, t)) : Nat}
          {==}

def view.u32.inc_exact(+a: U32, +b: U32, +h: {U32.is_lt(a, b) == True{} : Bool}) ->
  {U32.to_nat(U32.inc(a)) == 1n+U32.to_nat(a) : Nat}:
  match a:
    case U32{+w}:
      view.word.inc_exact(32n, w,
        N.le_trans(2n+Word.to_nat(32n, w), 1n+U32.to_nat(b), N.D(32n, 1n),
          view.u32.lt_to_nat(U32{w}, b, h), view.u32.to_nat_lt32(b)))

def view.borrow(c: Bool) -> Nat:
  match c:
    case True{}:
      0n
    case False{}:
      1n

def view.nat.add_double_both(+x: Nat, +y: Nat) -> {Nat.add(Nat.double(x), Nat.double(y)) == Nat.double(Nat.add(x, y)) : Nat}:
  Equal.sym(Nat, Nat.double(Nat.add(x, y)), Nat.add(Nat.double(x), Nat.double(y)), N.double_add(x, y))

def view.nat.le_double_r1_cancel(a: Nat, b: Nat, h: N.Le(Nat.double(a), 1n+Nat.double(b))) -> N.Le(a, b):
  match a b:
    case 0n _:
      N.le_zero(b)
    case 1n+p 0n:
      Empty.absurd(N.Le(1n+p, 0n), h)
    case 1n+p 1n+q:
      view.nat.le_double_r1_cancel(p, q, h)

def view.word.sub_exact(+n: Nat, a: Word(n), b: Word(n), c: Bool,
  h: N.Le(Nat.add(Word.to_nat(n, b), view.borrow(c)), Word.to_nat(n, a))) ->
  {Nat.add(Word.to_nat(n, Word.adc(n, a, b, True{}, c)), Nat.add(Word.to_nat(n, b), view.borrow(c))) == Word.to_nat(n, a) : Nat}:
  match n:
    case 0n:
      match a b c:
        case WNil{} WNil{} True{}:
          {==}
        case WNil{} WNil{} False{}:
          Empty.absurd({1n == 0n : Nat}, h)
    case 1n+p:
      match a b c:
        case WCon{False{}, +at} WCon{False{}, +bt} True{}:
          +ht = view.nat.le_double_cancel(Word.to_nat(p, bt), Word.to_nat(p, at),
            (%N.add_zero(Nat.double(Word.to_nat(p, bt))) : N.Le(_, Nat.double(Word.to_nat(p, at))); h))
          +ih = view.word.sub_exact(p, at, bt, True{},
            (%Equal.sym(Nat, Nat.add(Word.to_nat(p, bt), 0n), Word.to_nat(p, bt), N.add_zero(Word.to_nat(p, bt))) : N.Le(_, Word.to_nat(p, at)); ht))
          %Equal.sym(Nat, Nat.add(Nat.double(Word.to_nat(p, bt)), 0n), Nat.double(Word.to_nat(p, bt)), N.add_zero(Nat.double(Word.to_nat(p, bt)))) :
            {Nat.add(Nat.double(Word.to_nat(p, Word.adc(p, at, bt, True{}, True{}))), _) == Nat.double(Word.to_nat(p, at)) : Nat}
          Equal.trans(Nat, Nat.add(Nat.double(Word.to_nat(p, Word.adc(p, at, bt, True{}, True{}))), Nat.double(Word.to_nat(p, bt))),
            Nat.double(Nat.add(Word.to_nat(p, Word.adc(p, at, bt, True{}, True{})), Word.to_nat(p, bt))), Nat.double(Word.to_nat(p, at)),
            view.nat.add_double_both(Word.to_nat(p, Word.adc(p, at, bt, True{}, True{})), Word.to_nat(p, bt)),
            Equal.cong(Nat, Nat, z => Nat.double(z), Nat.add(Word.to_nat(p, Word.adc(p, at, bt, True{}, True{})), Word.to_nat(p, bt)), Word.to_nat(p, at),
              Equal.trans(Nat, Nat.add(Word.to_nat(p, Word.adc(p, at, bt, True{}, True{})), Word.to_nat(p, bt)),
                Nat.add(Word.to_nat(p, Word.adc(p, at, bt, True{}, True{})), Nat.add(Word.to_nat(p, bt), 0n)), Word.to_nat(p, at),
                Equal.cong(Nat, Nat, z => Nat.add(Word.to_nat(p, Word.adc(p, at, bt, True{}, True{})), z), Word.to_nat(p, bt), Nat.add(Word.to_nat(p, bt), 0n),
                  Equal.sym(Nat, Nat.add(Word.to_nat(p, bt), 0n), Word.to_nat(p, bt), N.add_zero(Word.to_nat(p, bt)))), ih)))
        case WCon{False{}, +at} WCon{False{}, +bt} False{}:
          +ht = view.nat.le_double_succ_cancel(Word.to_nat(p, bt), Word.to_nat(p, at),
            (%view.nat.add_1(Nat.double(Word.to_nat(p, bt))) : N.Le(_, Nat.double(Word.to_nat(p, at))); h))
          +ih = view.word.sub_exact(p, at, bt, False{},
            (%Equal.sym(Nat, Nat.add(Word.to_nat(p, bt), 1n), 1n+Word.to_nat(p, bt), view.nat.add_1(Word.to_nat(p, bt))) : N.Le(_, Word.to_nat(p, at)); ht))
          %Equal.sym(Nat, Nat.add(Nat.double(Word.to_nat(p, bt)), 1n), 1n+Nat.double(Word.to_nat(p, bt)), view.nat.add_1(Nat.double(Word.to_nat(p, bt)))) :
            {Nat.add(1n+Nat.double(Word.to_nat(p, Word.adc(p, at, bt, True{}, False{}))), _) == Nat.double(Word.to_nat(p, at)) : Nat}
          %Equal.sym(Nat, Nat.add(Nat.double(Word.to_nat(p, Word.adc(p, at, bt, True{}, False{}))), 1n+Nat.double(Word.to_nat(p, bt))),
            1n+Nat.add(Nat.double(Word.to_nat(p, Word.adc(p, at, bt, True{}, False{}))), Nat.double(Word.to_nat(p, bt))),
            N.add_succ_r(Nat.double(Word.to_nat(p, Word.adc(p, at, bt, True{}, False{}))), Nat.double(Word.to_nat(p, bt)))) :
            {1n+_ == Nat.double(Word.to_nat(p, at)) : Nat}
          Equal.trans(Nat, 2n+Nat.add(Nat.double(Word.to_nat(p, Word.adc(p, at, bt, True{}, False{}))), Nat.double(Word.to_nat(p, bt))),
            Nat.double(1n+Nat.add(Word.to_nat(p, Word.adc(p, at, bt, True{}, False{})), Word.to_nat(p, bt))), Nat.double(Word.to_nat(p, at)),
            Equal.cong(Nat, Nat, z => 2n+z,
              Nat.add(Nat.double(Word.to_nat(p, Word.adc(p, at, bt, True{}, False{}))), Nat.double(Word.to_nat(p, bt))),
              Nat.double(Nat.add(Word.to_nat(p, Word.adc(p, at, bt, True{}, False{})), Word.to_nat(p, bt))),
              view.nat.add_double_both(Word.to_nat(p, Word.adc(p, at, bt, True{}, False{})), Word.to_nat(p, bt))),
            Equal.cong(Nat, Nat, z => Nat.double(z), 1n+Nat.add(Word.to_nat(p, Word.adc(p, at, bt, True{}, False{})), Word.to_nat(p, bt)), Word.to_nat(p, at),
              Equal.trans(Nat, 1n+Nat.add(Word.to_nat(p, Word.adc(p, at, bt, True{}, False{})), Word.to_nat(p, bt)),
                Nat.add(Word.to_nat(p, Word.adc(p, at, bt, True{}, False{})), Nat.add(Word.to_nat(p, bt), 1n)), Word.to_nat(p, at),
                Equal.trans(Nat, 1n+Nat.add(Word.to_nat(p, Word.adc(p, at, bt, True{}, False{})), Word.to_nat(p, bt)),
                  Nat.add(Word.to_nat(p, Word.adc(p, at, bt, True{}, False{})), 1n+Word.to_nat(p, bt)),
                  Nat.add(Word.to_nat(p, Word.adc(p, at, bt, True{}, False{})), Nat.add(Word.to_nat(p, bt), 1n)),
                  Equal.sym(Nat, Nat.add(Word.to_nat(p, Word.adc(p, at, bt, True{}, False{})), 1n+Word.to_nat(p, bt)),
                    1n+Nat.add(Word.to_nat(p, Word.adc(p, at, bt, True{}, False{})), Word.to_nat(p, bt)),
                    N.add_succ_r(Word.to_nat(p, Word.adc(p, at, bt, True{}, False{})), Word.to_nat(p, bt))),
                  Equal.cong(Nat, Nat, z => Nat.add(Word.to_nat(p, Word.adc(p, at, bt, True{}, False{})), z),
                    1n+Word.to_nat(p, bt), Nat.add(Word.to_nat(p, bt), 1n),
                    Equal.sym(Nat, Nat.add(Word.to_nat(p, bt), 1n), 1n+Word.to_nat(p, bt), view.nat.add_1(Word.to_nat(p, bt))))), ih)))
        case WCon{False{}, +at} WCon{True{}, +bt} True{}:
          +ht = view.nat.le_double_succ_cancel(Word.to_nat(p, bt), Word.to_nat(p, at),
            (%N.add_zero(1n+Nat.double(Word.to_nat(p, bt))) : N.Le(_, Nat.double(Word.to_nat(p, at))); h))
          +ih = view.word.sub_exact(p, at, bt, False{},
            (%Equal.sym(Nat, Nat.add(Word.to_nat(p, bt), 1n), 1n+Word.to_nat(p, bt), view.nat.add_1(Word.to_nat(p, bt))) : N.Le(_, Word.to_nat(p, at)); ht))
          %Equal.sym(Nat, Nat.add(1n+Nat.double(Word.to_nat(p, bt)), 0n), 1n+Nat.double(Word.to_nat(p, bt)), N.add_zero(1n+Nat.double(Word.to_nat(p, bt)))) :
            {Nat.add(1n+Nat.double(Word.to_nat(p, Word.adc(p, at, bt, True{}, False{}))), _) == Nat.double(Word.to_nat(p, at)) : Nat}
          %Equal.sym(Nat, Nat.add(Nat.double(Word.to_nat(p, Word.adc(p, at, bt, True{}, False{}))), 1n+Nat.double(Word.to_nat(p, bt))),
            1n+Nat.add(Nat.double(Word.to_nat(p, Word.adc(p, at, bt, True{}, False{}))), Nat.double(Word.to_nat(p, bt))),
            N.add_succ_r(Nat.double(Word.to_nat(p, Word.adc(p, at, bt, True{}, False{}))), Nat.double(Word.to_nat(p, bt)))) :
            {1n+_ == Nat.double(Word.to_nat(p, at)) : Nat}
          Equal.trans(Nat, 2n+Nat.add(Nat.double(Word.to_nat(p, Word.adc(p, at, bt, True{}, False{}))), Nat.double(Word.to_nat(p, bt))),
            Nat.double(1n+Nat.add(Word.to_nat(p, Word.adc(p, at, bt, True{}, False{})), Word.to_nat(p, bt))), Nat.double(Word.to_nat(p, at)),
            Equal.cong(Nat, Nat, z => 2n+z,
              Nat.add(Nat.double(Word.to_nat(p, Word.adc(p, at, bt, True{}, False{}))), Nat.double(Word.to_nat(p, bt))),
              Nat.double(Nat.add(Word.to_nat(p, Word.adc(p, at, bt, True{}, False{})), Word.to_nat(p, bt))),
              view.nat.add_double_both(Word.to_nat(p, Word.adc(p, at, bt, True{}, False{})), Word.to_nat(p, bt))),
            Equal.cong(Nat, Nat, z => Nat.double(z), 1n+Nat.add(Word.to_nat(p, Word.adc(p, at, bt, True{}, False{})), Word.to_nat(p, bt)), Word.to_nat(p, at),
              Equal.trans(Nat, 1n+Nat.add(Word.to_nat(p, Word.adc(p, at, bt, True{}, False{})), Word.to_nat(p, bt)),
                Nat.add(Word.to_nat(p, Word.adc(p, at, bt, True{}, False{})), Nat.add(Word.to_nat(p, bt), 1n)), Word.to_nat(p, at),
                Equal.trans(Nat, 1n+Nat.add(Word.to_nat(p, Word.adc(p, at, bt, True{}, False{})), Word.to_nat(p, bt)),
                  Nat.add(Word.to_nat(p, Word.adc(p, at, bt, True{}, False{})), 1n+Word.to_nat(p, bt)),
                  Nat.add(Word.to_nat(p, Word.adc(p, at, bt, True{}, False{})), Nat.add(Word.to_nat(p, bt), 1n)),
                  Equal.sym(Nat, Nat.add(Word.to_nat(p, Word.adc(p, at, bt, True{}, False{})), 1n+Word.to_nat(p, bt)),
                    1n+Nat.add(Word.to_nat(p, Word.adc(p, at, bt, True{}, False{})), Word.to_nat(p, bt)),
                    N.add_succ_r(Word.to_nat(p, Word.adc(p, at, bt, True{}, False{})), Word.to_nat(p, bt))),
                  Equal.cong(Nat, Nat, z => Nat.add(Word.to_nat(p, Word.adc(p, at, bt, True{}, False{})), z),
                    1n+Word.to_nat(p, bt), Nat.add(Word.to_nat(p, bt), 1n),
                    Equal.sym(Nat, Nat.add(Word.to_nat(p, bt), 1n), 1n+Word.to_nat(p, bt), view.nat.add_1(Word.to_nat(p, bt))))), ih)))
        case WCon{False{}, +at} WCon{True{}, +bt} False{}:
          +ht = view.nat.le_double_cancel(1n+Word.to_nat(p, bt), Word.to_nat(p, at),
            (%view.nat.add_1(1n+Nat.double(Word.to_nat(p, bt))) : N.Le(_, Nat.double(Word.to_nat(p, at))); h))
          +ih = view.word.sub_exact(p, at, bt, False{},
            (%Equal.sym(Nat, Nat.add(Word.to_nat(p, bt), 1n), 1n+Word.to_nat(p, bt), view.nat.add_1(Word.to_nat(p, bt))) : N.Le(_, Word.to_nat(p, at)); ht))
          %Equal.sym(Nat, Nat.add(1n+Nat.double(Word.to_nat(p, bt)), 1n), 2n+Nat.double(Word.to_nat(p, bt)), view.nat.add_1(1n+Nat.double(Word.to_nat(p, bt)))) :
            {Nat.add(Nat.double(Word.to_nat(p, Word.adc(p, at, bt, True{}, False{}))), _) == Nat.double(Word.to_nat(p, at)) : Nat}
          Equal.trans(Nat, Nat.add(Nat.double(Word.to_nat(p, Word.adc(p, at, bt, True{}, False{}))), Nat.double(1n+Word.to_nat(p, bt))),
            Nat.double(Nat.add(Word.to_nat(p, Word.adc(p, at, bt, True{}, False{})), 1n+Word.to_nat(p, bt))), Nat.double(Word.to_nat(p, at)),
            view.nat.add_double_both(Word.to_nat(p, Word.adc(p, at, bt, True{}, False{})), 1n+Word.to_nat(p, bt)),
            Equal.cong(Nat, Nat, z => Nat.double(z), Nat.add(Word.to_nat(p, Word.adc(p, at, bt, True{}, False{})), 1n+Word.to_nat(p, bt)), Word.to_nat(p, at),
              Equal.trans(Nat, Nat.add(Word.to_nat(p, Word.adc(p, at, bt, True{}, False{})), 1n+Word.to_nat(p, bt)),
                Nat.add(Word.to_nat(p, Word.adc(p, at, bt, True{}, False{})), Nat.add(Word.to_nat(p, bt), 1n)), Word.to_nat(p, at),
                Equal.cong(Nat, Nat, z => Nat.add(Word.to_nat(p, Word.adc(p, at, bt, True{}, False{})), z),
                  1n+Word.to_nat(p, bt), Nat.add(Word.to_nat(p, bt), 1n),
                  Equal.sym(Nat, Nat.add(Word.to_nat(p, bt), 1n), 1n+Word.to_nat(p, bt), view.nat.add_1(Word.to_nat(p, bt)))), ih)))
        case WCon{True{}, +at} WCon{False{}, +bt} True{}:
          +ht = view.nat.le_double_r1_cancel(Word.to_nat(p, bt), Word.to_nat(p, at),
            (%N.add_zero(Nat.double(Word.to_nat(p, bt))) : N.Le(_, 1n+Nat.double(Word.to_nat(p, at))); h))
          +ih = view.word.sub_exact(p, at, bt, True{},
            (%Equal.sym(Nat, Nat.add(Word.to_nat(p, bt), 0n), Word.to_nat(p, bt), N.add_zero(Word.to_nat(p, bt))) : N.Le(_, Word.to_nat(p, at)); ht))
          %Equal.sym(Nat, Nat.add(Nat.double(Word.to_nat(p, bt)), 0n), Nat.double(Word.to_nat(p, bt)), N.add_zero(Nat.double(Word.to_nat(p, bt)))) :
            {Nat.add(1n+Nat.double(Word.to_nat(p, Word.adc(p, at, bt, True{}, True{}))), _) == 1n+Nat.double(Word.to_nat(p, at)) : Nat}
          Equal.cong(Nat, Nat, z => 1n+z,
            Nat.add(Nat.double(Word.to_nat(p, Word.adc(p, at, bt, True{}, True{}))), Nat.double(Word.to_nat(p, bt))), Nat.double(Word.to_nat(p, at)),
            Equal.trans(Nat, Nat.add(Nat.double(Word.to_nat(p, Word.adc(p, at, bt, True{}, True{}))), Nat.double(Word.to_nat(p, bt))),
              Nat.double(Nat.add(Word.to_nat(p, Word.adc(p, at, bt, True{}, True{})), Word.to_nat(p, bt))), Nat.double(Word.to_nat(p, at)),
              view.nat.add_double_both(Word.to_nat(p, Word.adc(p, at, bt, True{}, True{})), Word.to_nat(p, bt)),
              Equal.cong(Nat, Nat, z => Nat.double(z), Nat.add(Word.to_nat(p, Word.adc(p, at, bt, True{}, True{})), Word.to_nat(p, bt)), Word.to_nat(p, at),
                Equal.trans(Nat, Nat.add(Word.to_nat(p, Word.adc(p, at, bt, True{}, True{})), Word.to_nat(p, bt)),
                  Nat.add(Word.to_nat(p, Word.adc(p, at, bt, True{}, True{})), Nat.add(Word.to_nat(p, bt), 0n)), Word.to_nat(p, at),
                  Equal.cong(Nat, Nat, z => Nat.add(Word.to_nat(p, Word.adc(p, at, bt, True{}, True{})), z), Word.to_nat(p, bt), Nat.add(Word.to_nat(p, bt), 0n),
                    Equal.sym(Nat, Nat.add(Word.to_nat(p, bt), 0n), Word.to_nat(p, bt), N.add_zero(Word.to_nat(p, bt)))), ih))))
        case WCon{True{}, +at} WCon{False{}, +bt} False{}:
          +ht = view.nat.le_double_cancel(Word.to_nat(p, bt), Word.to_nat(p, at),
            (%view.nat.add_1(Nat.double(Word.to_nat(p, bt))) : N.Le(_, 1n+Nat.double(Word.to_nat(p, at))); h))
          +ih = view.word.sub_exact(p, at, bt, True{},
            (%Equal.sym(Nat, Nat.add(Word.to_nat(p, bt), 0n), Word.to_nat(p, bt), N.add_zero(Word.to_nat(p, bt))) : N.Le(_, Word.to_nat(p, at)); ht))
          %Equal.sym(Nat, Nat.add(Nat.double(Word.to_nat(p, bt)), 1n), 1n+Nat.double(Word.to_nat(p, bt)), view.nat.add_1(Nat.double(Word.to_nat(p, bt)))) :
            {Nat.add(Nat.double(Word.to_nat(p, Word.adc(p, at, bt, True{}, True{}))), _) == 1n+Nat.double(Word.to_nat(p, at)) : Nat}
          %Equal.sym(Nat, Nat.add(Nat.double(Word.to_nat(p, Word.adc(p, at, bt, True{}, True{}))), 1n+Nat.double(Word.to_nat(p, bt))),
            1n+Nat.add(Nat.double(Word.to_nat(p, Word.adc(p, at, bt, True{}, True{}))), Nat.double(Word.to_nat(p, bt))),
            N.add_succ_r(Nat.double(Word.to_nat(p, Word.adc(p, at, bt, True{}, True{}))), Nat.double(Word.to_nat(p, bt)))) :
            {_ == 1n+Nat.double(Word.to_nat(p, at)) : Nat}
          Equal.cong(Nat, Nat, z => 1n+z,
            Nat.add(Nat.double(Word.to_nat(p, Word.adc(p, at, bt, True{}, True{}))), Nat.double(Word.to_nat(p, bt))), Nat.double(Word.to_nat(p, at)),
            Equal.trans(Nat, Nat.add(Nat.double(Word.to_nat(p, Word.adc(p, at, bt, True{}, True{}))), Nat.double(Word.to_nat(p, bt))),
              Nat.double(Nat.add(Word.to_nat(p, Word.adc(p, at, bt, True{}, True{})), Word.to_nat(p, bt))), Nat.double(Word.to_nat(p, at)),
              view.nat.add_double_both(Word.to_nat(p, Word.adc(p, at, bt, True{}, True{})), Word.to_nat(p, bt)),
              Equal.cong(Nat, Nat, z => Nat.double(z), Nat.add(Word.to_nat(p, Word.adc(p, at, bt, True{}, True{})), Word.to_nat(p, bt)), Word.to_nat(p, at),
                Equal.trans(Nat, Nat.add(Word.to_nat(p, Word.adc(p, at, bt, True{}, True{})), Word.to_nat(p, bt)),
                  Nat.add(Word.to_nat(p, Word.adc(p, at, bt, True{}, True{})), Nat.add(Word.to_nat(p, bt), 0n)), Word.to_nat(p, at),
                  Equal.cong(Nat, Nat, z => Nat.add(Word.to_nat(p, Word.adc(p, at, bt, True{}, True{})), z), Word.to_nat(p, bt), Nat.add(Word.to_nat(p, bt), 0n),
                    Equal.sym(Nat, Nat.add(Word.to_nat(p, bt), 0n), Word.to_nat(p, bt), N.add_zero(Word.to_nat(p, bt)))), ih))))
        case WCon{True{}, +at} WCon{True{}, +bt} True{}:
          +ht = view.nat.le_double_cancel(Word.to_nat(p, bt), Word.to_nat(p, at),
            (%N.add_zero(1n+Nat.double(Word.to_nat(p, bt))) : N.Le(_, 1n+Nat.double(Word.to_nat(p, at))); h))
          +ih = view.word.sub_exact(p, at, bt, True{},
            (%Equal.sym(Nat, Nat.add(Word.to_nat(p, bt), 0n), Word.to_nat(p, bt), N.add_zero(Word.to_nat(p, bt))) : N.Le(_, Word.to_nat(p, at)); ht))
          %Equal.sym(Nat, Nat.add(1n+Nat.double(Word.to_nat(p, bt)), 0n), 1n+Nat.double(Word.to_nat(p, bt)), N.add_zero(1n+Nat.double(Word.to_nat(p, bt)))) :
            {Nat.add(Nat.double(Word.to_nat(p, Word.adc(p, at, bt, True{}, True{}))), _) == 1n+Nat.double(Word.to_nat(p, at)) : Nat}
          %Equal.sym(Nat, Nat.add(Nat.double(Word.to_nat(p, Word.adc(p, at, bt, True{}, True{}))), 1n+Nat.double(Word.to_nat(p, bt))),
            1n+Nat.add(Nat.double(Word.to_nat(p, Word.adc(p, at, bt, True{}, True{}))), Nat.double(Word.to_nat(p, bt))),
            N.add_succ_r(Nat.double(Word.to_nat(p, Word.adc(p, at, bt, True{}, True{}))), Nat.double(Word.to_nat(p, bt)))) :
            {_ == 1n+Nat.double(Word.to_nat(p, at)) : Nat}
          Equal.cong(Nat, Nat, z => 1n+z,
            Nat.add(Nat.double(Word.to_nat(p, Word.adc(p, at, bt, True{}, True{}))), Nat.double(Word.to_nat(p, bt))), Nat.double(Word.to_nat(p, at)),
            Equal.trans(Nat, Nat.add(Nat.double(Word.to_nat(p, Word.adc(p, at, bt, True{}, True{}))), Nat.double(Word.to_nat(p, bt))),
              Nat.double(Nat.add(Word.to_nat(p, Word.adc(p, at, bt, True{}, True{})), Word.to_nat(p, bt))), Nat.double(Word.to_nat(p, at)),
              view.nat.add_double_both(Word.to_nat(p, Word.adc(p, at, bt, True{}, True{})), Word.to_nat(p, bt)),
              Equal.cong(Nat, Nat, z => Nat.double(z), Nat.add(Word.to_nat(p, Word.adc(p, at, bt, True{}, True{})), Word.to_nat(p, bt)), Word.to_nat(p, at),
                Equal.trans(Nat, Nat.add(Word.to_nat(p, Word.adc(p, at, bt, True{}, True{})), Word.to_nat(p, bt)),
                  Nat.add(Word.to_nat(p, Word.adc(p, at, bt, True{}, True{})), Nat.add(Word.to_nat(p, bt), 0n)), Word.to_nat(p, at),
                  Equal.cong(Nat, Nat, z => Nat.add(Word.to_nat(p, Word.adc(p, at, bt, True{}, True{})), z), Word.to_nat(p, bt), Nat.add(Word.to_nat(p, bt), 0n),
                    Equal.sym(Nat, Nat.add(Word.to_nat(p, bt), 0n), Word.to_nat(p, bt), N.add_zero(Word.to_nat(p, bt)))), ih))))
        case WCon{True{}, +at} WCon{True{}, +bt} False{}:
          +ht = view.nat.le_double_succ_cancel(Word.to_nat(p, bt), Word.to_nat(p, at),
            (%view.nat.add_1(1n+Nat.double(Word.to_nat(p, bt))) : N.Le(_, 1n+Nat.double(Word.to_nat(p, at))); h))
          +ih = view.word.sub_exact(p, at, bt, False{},
            (%Equal.sym(Nat, Nat.add(Word.to_nat(p, bt), 1n), 1n+Word.to_nat(p, bt), view.nat.add_1(Word.to_nat(p, bt))) : N.Le(_, Word.to_nat(p, at)); ht))
          %Equal.sym(Nat, Nat.add(1n+Nat.double(Word.to_nat(p, bt)), 1n), 2n+Nat.double(Word.to_nat(p, bt)), view.nat.add_1(1n+Nat.double(Word.to_nat(p, bt)))) :
            {Nat.add(1n+Nat.double(Word.to_nat(p, Word.adc(p, at, bt, True{}, False{}))), _) == 1n+Nat.double(Word.to_nat(p, at)) : Nat}
          Equal.cong(Nat, Nat, z => 1n+z,
            Nat.add(Nat.double(Word.to_nat(p, Word.adc(p, at, bt, True{}, False{}))), Nat.double(1n+Word.to_nat(p, bt))), Nat.double(Word.to_nat(p, at)),
            Equal.trans(Nat, Nat.add(Nat.double(Word.to_nat(p, Word.adc(p, at, bt, True{}, False{}))), Nat.double(1n+Word.to_nat(p, bt))),
              Nat.double(Nat.add(Word.to_nat(p, Word.adc(p, at, bt, True{}, False{})), 1n+Word.to_nat(p, bt))), Nat.double(Word.to_nat(p, at)),
              view.nat.add_double_both(Word.to_nat(p, Word.adc(p, at, bt, True{}, False{})), 1n+Word.to_nat(p, bt)),
              Equal.cong(Nat, Nat, z => Nat.double(z), Nat.add(Word.to_nat(p, Word.adc(p, at, bt, True{}, False{})), 1n+Word.to_nat(p, bt)), Word.to_nat(p, at),
                Equal.trans(Nat, Nat.add(Word.to_nat(p, Word.adc(p, at, bt, True{}, False{})), 1n+Word.to_nat(p, bt)),
                  Nat.add(Word.to_nat(p, Word.adc(p, at, bt, True{}, False{})), Nat.add(Word.to_nat(p, bt), 1n)), Word.to_nat(p, at),
                  Equal.cong(Nat, Nat, z => Nat.add(Word.to_nat(p, Word.adc(p, at, bt, True{}, False{})), z),
                    1n+Word.to_nat(p, bt), Nat.add(Word.to_nat(p, bt), 1n),
                    Equal.sym(Nat, Nat.add(Word.to_nat(p, bt), 1n), 1n+Word.to_nat(p, bt), view.nat.add_1(Word.to_nat(p, bt)))), ih))))

def view.u32.sub_exact(+a: U32, +b: U32, h: N.Le(U32.to_nat(b), U32.to_nat(a))) ->
  {Nat.add(U32.to_nat(U32.sub(a, b)), U32.to_nat(b)) == U32.to_nat(a) : Nat}:
  match a b:
    case U32{+aw} U32{+bw}:
      +e1 = view.word.sub_exact(32n, aw, bw, True{},
        (%Equal.sym(Nat, Nat.add(Word.to_nat(32n, bw), 0n), Word.to_nat(32n, bw), N.add_zero(Word.to_nat(32n, bw))) :
          N.Le(_, Word.to_nat(32n, aw)); h))
      Equal.trans(Nat, Nat.add(Word.to_nat(32n, Word.sub(32n, aw, bw)), Word.to_nat(32n, bw)),
        Nat.add(Word.to_nat(32n, Word.sub(32n, aw, bw)), Nat.add(Word.to_nat(32n, bw), 0n)), Word.to_nat(32n, aw),
        Equal.cong(Nat, Nat, z => Nat.add(Word.to_nat(32n, Word.sub(32n, aw, bw)), z), Word.to_nat(32n, bw), Nat.add(Word.to_nat(32n, bw), 0n),
          Equal.sym(Nat, Nat.add(Word.to_nat(32n, bw), 0n), Word.to_nat(32n, bw), N.add_zero(Word.to_nat(32n, bw)))), e1)

def view.word.and_zero(+n: Nat, w: Word(n)) -> {Word.and(n, w, Word.zero(n)) == Word.zero(n) : Word(n)}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+p:
      match w:
        case WCon{False{}, t}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.and(p, t, Word.zero(p)), Word.zero(p), view.word.and_zero(p, t))
        case WCon{True{}, t}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.and(p, t, Word.zero(p)), Word.zero(p), view.word.and_zero(p, t))

def view.u32.and3_round(x: U32) -> {U32.to_nat(U32.from_nat(U32.to_nat(U32.and(x, 3)))) == U32.to_nat(U32.and(x, 3)) : Nat}:
  match x:
    case U32{WCon{False{}, WCon{False{}, t}}}:
      %Equal.sym(Word(30n), Word.and(30n, t, Word.zero(30n)), Word.zero(30n), view.word.and_zero(30n, t)) :
        {U32.to_nat(U32.from_nat(U32.to_nat(U32{WCon{False{}, WCon{False{}, _}}}))) == U32.to_nat(U32{WCon{False{}, WCon{False{}, _}}}) : Nat}
      {==}
    case U32{WCon{True{}, WCon{False{}, t}}}:
      %Equal.sym(Word(30n), Word.and(30n, t, Word.zero(30n)), Word.zero(30n), view.word.and_zero(30n, t)) :
        {U32.to_nat(U32.from_nat(U32.to_nat(U32{WCon{True{}, WCon{False{}, _}}}))) == U32.to_nat(U32{WCon{True{}, WCon{False{}, _}}}) : Nat}
      {==}
    case U32{WCon{False{}, WCon{True{}, t}}}:
      %Equal.sym(Word(30n), Word.and(30n, t, Word.zero(30n)), Word.zero(30n), view.word.and_zero(30n, t)) :
        {U32.to_nat(U32.from_nat(U32.to_nat(U32{WCon{False{}, WCon{True{}, _}}}))) == U32.to_nat(U32{WCon{False{}, WCon{True{}, _}}}) : Nat}
      {==}
    case U32{WCon{True{}, WCon{True{}, t}}}:
      %Equal.sym(Word(30n), Word.and(30n, t, Word.zero(30n)), Word.zero(30n), view.word.and_zero(30n, t)) :
        {U32.to_nat(U32.from_nat(U32.to_nat(U32{WCon{True{}, WCon{True{}, _}}}))) == U32.to_nat(U32{WCon{True{}, WCon{True{}, _}}}) : Nat}
      {==}

def view.kid.some(k: Nat, t: Bk.Term, +hk: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), Hp.V.bit(k))) == False{} : Bool}) ->
  &u:Bk.Term -> {Hp.V.kid(t, k) == Some{u} : Maybe<&2, Bk.Term>}:
  match k:
    case 0n:
      view.kid.zero(&u:Bk.Term -> {Hp.V.kid(t, 0n) == Some{u} : Maybe<&2, Bk.Term>}, Hp.V.tag(t), hk)
    case 1n:
      view.kid.zero(&u:Bk.Term -> {Hp.V.kid(t, 1n) == Some{u} : Maybe<&2, Bk.Term>}, Hp.V.tag(t), hk)
    case 2n:
      match t:
        case Bk.Term.Var{i}:
          K.bool.tf(&u:Bk.Term -> {Hp.V.kid(Bk.Term.Var{i}, 2n) == Some{u} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Ref{nm}:
          K.bool.tf(&u:Bk.Term -> {Hp.V.kid(Bk.Term.Ref{nm}, 2n) == Some{u} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Ann{a, b}:
          Tuple{a, {==}}
        case Bk.Term.Let{q, a, b}:
          Tuple{a, {==}}
        case Bk.Term.Typ{a}:
          Tuple{a, {==}}
        case Bk.Term.Min{a, b}:
          Tuple{a, {==}}
        case Bk.Term.All{q, a, b}:
          Tuple{a, {==}}
        case Bk.Term.Lam{q, a}:
          Tuple{a, {==}}
        case Bk.Term.App{q, a, b}:
          Tuple{a, {==}}
        case Bk.Term.Sig{q, a, b}:
          Tuple{a, {==}}
        case Bk.Term.Tup{q, a, b}:
          Tuple{a, {==}}
        case Bk.Term.Prj{a}:
          Tuple{a, {==}}
        case Bk.Term.Enu{ks}:
          K.bool.tf(&u:Bk.Term -> {Hp.V.kid(Bk.Term.Enu{ks}, 2n) == Some{u} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Lab{nm}:
          K.bool.tf(&u:Bk.Term -> {Hp.V.kid(Bk.Term.Lab{nm}, 2n) == Some{u} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Mat{nm, a, b}:
          K.bool.tf(&u:Bk.Term -> {Hp.V.kid(Bk.Term.Mat{nm, a, b}, 2n) == Some{u} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Efq{}:
          K.bool.tf(&u:Bk.Term -> {Hp.V.kid(Bk.Term.Efq{}, 2n) == Some{u} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Eql{a, b, u}:
          Tuple{a, {==}}
        case Bk.Term.Rfl{}:
          K.bool.tf(&u:Bk.Term -> {Hp.V.kid(Bk.Term.Rfl{}, 2n) == Some{u} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Rwt{a, b, u}:
          Tuple{a, {==}}
    case 3n:
      match t:
        case Bk.Term.Var{i}:
          K.bool.tf(&u:Bk.Term -> {Hp.V.kid(Bk.Term.Var{i}, 3n) == Some{u} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Ref{nm}:
          K.bool.tf(&u:Bk.Term -> {Hp.V.kid(Bk.Term.Ref{nm}, 3n) == Some{u} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Ann{a, b}:
          Tuple{b, {==}}
        case Bk.Term.Let{q, a, b}:
          Tuple{b, {==}}
        case Bk.Term.Typ{a}:
          K.bool.tf(&u:Bk.Term -> {Hp.V.kid(Bk.Term.Typ{a}, 3n) == Some{u} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Min{a, b}:
          Tuple{b, {==}}
        case Bk.Term.All{q, a, b}:
          Tuple{b, {==}}
        case Bk.Term.Lam{q, a}:
          K.bool.tf(&u:Bk.Term -> {Hp.V.kid(Bk.Term.Lam{q, a}, 3n) == Some{u} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.App{q, a, b}:
          Tuple{b, {==}}
        case Bk.Term.Sig{q, a, b}:
          Tuple{b, {==}}
        case Bk.Term.Tup{q, a, b}:
          Tuple{b, {==}}
        case Bk.Term.Prj{a}:
          K.bool.tf(&u:Bk.Term -> {Hp.V.kid(Bk.Term.Prj{a}, 3n) == Some{u} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Enu{ks}:
          K.bool.tf(&u:Bk.Term -> {Hp.V.kid(Bk.Term.Enu{ks}, 3n) == Some{u} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Lab{nm}:
          K.bool.tf(&u:Bk.Term -> {Hp.V.kid(Bk.Term.Lab{nm}, 3n) == Some{u} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Mat{nm, a, b}:
          Tuple{a, {==}}
        case Bk.Term.Efq{}:
          K.bool.tf(&u:Bk.Term -> {Hp.V.kid(Bk.Term.Efq{}, 3n) == Some{u} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Eql{a, b, u}:
          Tuple{b, {==}}
        case Bk.Term.Rfl{}:
          K.bool.tf(&u:Bk.Term -> {Hp.V.kid(Bk.Term.Rfl{}, 3n) == Some{u} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Rwt{a, b, u}:
          Tuple{b, {==}}
    case 4n:
      match t:
        case Bk.Term.Var{i}:
          K.bool.tf(&u:Bk.Term -> {Hp.V.kid(Bk.Term.Var{i}, 4n) == Some{u} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Ref{nm}:
          K.bool.tf(&u:Bk.Term -> {Hp.V.kid(Bk.Term.Ref{nm}, 4n) == Some{u} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Ann{a, b}:
          K.bool.tf(&u:Bk.Term -> {Hp.V.kid(Bk.Term.Ann{a, b}, 4n) == Some{u} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Let{q, a, b}:
          K.bool.tf(&u:Bk.Term -> {Hp.V.kid(Bk.Term.Let{q, a, b}, 4n) == Some{u} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Typ{a}:
          K.bool.tf(&u:Bk.Term -> {Hp.V.kid(Bk.Term.Typ{a}, 4n) == Some{u} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Min{a, b}:
          K.bool.tf(&u:Bk.Term -> {Hp.V.kid(Bk.Term.Min{a, b}, 4n) == Some{u} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.All{q, a, b}:
          K.bool.tf(&u:Bk.Term -> {Hp.V.kid(Bk.Term.All{q, a, b}, 4n) == Some{u} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Lam{q, a}:
          K.bool.tf(&u:Bk.Term -> {Hp.V.kid(Bk.Term.Lam{q, a}, 4n) == Some{u} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.App{q, a, b}:
          K.bool.tf(&u:Bk.Term -> {Hp.V.kid(Bk.Term.App{q, a, b}, 4n) == Some{u} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Sig{q, a, b}:
          K.bool.tf(&u:Bk.Term -> {Hp.V.kid(Bk.Term.Sig{q, a, b}, 4n) == Some{u} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Tup{q, a, b}:
          K.bool.tf(&u:Bk.Term -> {Hp.V.kid(Bk.Term.Tup{q, a, b}, 4n) == Some{u} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Prj{a}:
          K.bool.tf(&u:Bk.Term -> {Hp.V.kid(Bk.Term.Prj{a}, 4n) == Some{u} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Enu{ks}:
          K.bool.tf(&u:Bk.Term -> {Hp.V.kid(Bk.Term.Enu{ks}, 4n) == Some{u} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Lab{nm}:
          K.bool.tf(&u:Bk.Term -> {Hp.V.kid(Bk.Term.Lab{nm}, 4n) == Some{u} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Mat{nm, a, b}:
          Tuple{b, {==}}
        case Bk.Term.Efq{}:
          K.bool.tf(&u:Bk.Term -> {Hp.V.kid(Bk.Term.Efq{}, 4n) == Some{u} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Eql{a, b, u}:
          Tuple{u, {==}}
        case Bk.Term.Rfl{}:
          K.bool.tf(&u:Bk.Term -> {Hp.V.kid(Bk.Term.Rfl{}, 4n) == Some{u} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Rwt{a, b, u}:
          Tuple{u, {==}}
    case 5n+p:
      view.kid.zero(&u:Bk.Term -> {Hp.V.kid(t, 5n+p) == Some{u} : Maybe<&2, Bk.Term>}, Hp.V.tag(t), hk)

def view.rc_fv.use_some(+t: Bk.Term, +k: Nat, p: &u:Bk.Term -> {Hp.V.kid(t, k) == Some{u} : Maybe<&2, Bk.Term>},
  +f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +ch: U32, +d: Nat, +e: Nat, +b: Nat,
  +ekid: {Hp.V.tm(f, x, m, ch, Nat.add(e, b)) == Hp.V.kid(t, k) : Maybe<&2, Bk.Term>},
  +hlt_c: {U32.is_lt(Hp.Fv(m, ch), 524287) == True{} : Bool},
  +hfc_db: {Nat.is_le(U32.to_nat(Hp.Fv(m, ch)), Nat.add(d, b)) == True{} : Bool},
  ih: @u: Bk.Term -> {U32.is_lt(Hp.Fv(m, ch), 524287) == True{} : Bool} ->
    {Nat.is_le(U32.to_nat(Hp.Fv(m, ch)), Nat.add(d, b)) == True{} : Bool} ->
    {Hp.V.tm(f, x, m, ch, Nat.add(e, b)) == Some{u} : Maybe<&2, Bk.Term>} ->
    {Hp.V.rc(f, m, ch, Nat.add(d, b)) == True{} : Bool}) ->
  {Hp.V.rc(f, m, ch, Nat.add(d, b)) == True{} : Bool}:
  match p:
    case Tuple{u, hu}:
      ih(u, hlt_c, hfc_db, Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, ch, Nat.add(e, b)), Hp.V.kid(t, k), Some{u}, ekid, hu))

def view.rc_fv.kid(+f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +e: Nat, +k: Nat, +bit: U32, +t: Bk.Term,
  +ebit: {Hp.V.bit(k) == bit : U32},
  +emk: {Hp.V.mask(m, c) == Hs.Tbl.mask(Hp.Tg(m, c)) : U32},
  +hs: {U32.is_lt(Hp.Fv(m, c), 524287) == True{} : Bool},
  +hf: {Nat.is_le(U32.to_nat(Hp.Fv(m, c)), d) == True{} : Bool},
  +hkle: {U32.is_le(Hp.V.fv.kid(m, c, k, bit), Hp.Fv(m, c)) == True{} : Bool},
  +r: {Hp.V.tm(1n+f, x, m, c, e) == Some{t} : Maybe<&2, Bk.Term>},
  ih: @u: Bk.Term -> {U32.is_lt(Hp.Fv(m, Hp.Fd(k, m, c)), 524287) == True{} : Bool} ->
    {Nat.is_le(U32.to_nat(Hp.Fv(m, Hp.Fd(k, m, c))), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), k))) == True{} : Bool} ->
    {Hp.V.tm(f, x, m, Hp.Fd(k, m, c), Nat.add(e, Hs.Tbl.bind(Hp.Tg(m, c), k))) == Some{u} : Maybe<&2, Bk.Term>} ->
    {Hp.V.rc(f, m, Hp.Fd(k, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), k))) == True{} : Bool}) ->
  {Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), bit), Hp.V.rc(f, m, Hp.Fd(k, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), k)))) == True{} : Bool}:
  K.bool.case(U32.is_zero(U32.and(Hp.V.mask(m, c), bit)),
    {Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), bit), Hp.V.rc(f, m, Hp.Fd(k, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), k)))) == True{} : Bool},
    ht => K.bool.or_l(U32.is_zero(U32.and(Hp.V.mask(m, c), bit)), Hp.V.rc(f, m, Hp.Fd(k, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), k))), ht),
    hzk =>
      +hzt = {(%emk : {U32.is_zero(U32.and(_, bit)) == False{} : Bool}; hzk) : {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), bit)) == False{} : Bool}}
      +hzb = {(%Equal.sym(U32, Hp.V.bit(k), bit, ebit) : {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), _)) == False{} : Bool}; hzt) :
        {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), Hp.V.bit(k))) == False{} : Bool}}
      +etg = Hp.view.tag(1n+f, x, m, c, e, t, r)
      +hzv = {(%etg : {U32.is_zero(U32.and(Hs.Tbl.mask(_), Hp.V.bit(k))) == False{} : Bool}; hzb) :
        {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), Hp.V.bit(k))) == False{} : Bool}}
      +ch = Hp.Fd(k, m, c)
      +b = Hs.Tbl.bind(Hp.Tg(m, c), k)
      +bu = U32.from_nat(b)
      +fvc = Hp.Fv(m, ch)
      +fvk = Mc.Img.down(fvc, bu)
      +efvk = {(%Equal.sym(Bool, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), bit)), False{}, hzt) :
        {Bool.pick(U32, _, 0, fvk) == fvk : U32}; {==}) : {Hp.V.fv.kid(m, c, k, bit) == fvk : U32}}
      +hle_k = {(%efvk : {U32.is_le(_, Hp.Fv(m, c)) == True{} : Bool}; hkle) : {U32.is_le(fvk, Hp.Fv(m, c)) == True{} : Bool}}
      +hlt_k = view.u32.of_nat_lt(fvk, 524287,
        N.le_trans(1n+U32.to_nat(fvk), 1n+U32.to_nat(Hp.Fv(m, c)), U32.to_nat(524287),
          view.nat.le_succ_both(U32.to_nat(fvk), U32.to_nat(Hp.Fv(m, c)), view.u32.le_to_nat(fvk, Hp.Fv(m, c), hle_k)),
          view.u32.lt_to_nat(Hp.Fv(m, c), 524287, hs)))
      +hne_c = K.bool.case(U32.is_eq(fvc, 524287), {U32.is_eq(fvc, 524287) == False{} : Bool},
        heq =>
          +ef5 = {(%Equal.sym(Bool, U32.is_eq(fvc, 524287), True{}, heq) :
            {Bool.pick(U32, _, 524287, Bool.pick(U32, U32.is_gt(fvc, bu), U32.sub(fvc, bu), 0)) == 524287 : U32}; {==}) : {fvk == 524287 : U32}}
          K.bool.ff({U32.is_eq(fvc, 524287) == False{} : Bool}, (%ef5 : {U32.is_lt(_, 524287) == True{} : Bool}; hlt_k)),
        hne => hne)
      +hlt_c = view.u32.le_ne_lt(fvc, 524287, view.u32.shrn13_le(Hp.Fd(0n, m, ch)), hne_c)
      +ebu = view.u32.and3_round(U32.shrn(Cr.Cir.Cell.get(3n, Hs.Tbl.cell(Hp.Tg(m, c))), Nat.mul(2n, Nat.sub(k, 2n))))
      +hfk_d = N.le_trans(U32.to_nat(fvk), U32.to_nat(Hp.Fv(m, c)), d, view.u32.le_to_nat(fvk, Hp.Fv(m, c), hle_k),
        view.nat.le_to_T(U32.to_nat(Hp.Fv(m, c)), d, hf))
      +hfc_db = K.bool.case(U32.is_gt(fvc, bu), {Nat.is_le(U32.to_nat(fvc), Nat.add(d, b)) == True{} : Bool},
        hgt =>
          +esub =
            {(%Equal.sym(Bool, U32.is_eq(fvc, 524287), False{}, hne_c) :
              {Bool.pick(U32, _, 524287, Bool.pick(U32, U32.is_gt(fvc, bu), U32.sub(fvc, bu), 0)) == U32.sub(fvc, bu) : U32};
            (%Equal.sym(Bool, U32.is_gt(fvc, bu), True{}, hgt) :
              {Bool.pick(U32, _, U32.sub(fvc, bu), 0) == U32.sub(fvc, bu) : U32}; {==})) : {fvk == U32.sub(fvc, bu) : U32}}
          +hadd = view.u32.sub_exact(fvc, bu, N.weaken(U32.to_nat(bu), U32.to_nat(fvc), view.u32.gt_to_nat(fvc, bu, hgt)))
          +hsum = N.add_mono(U32.to_nat(U32.sub(fvc, bu)), d, U32.to_nat(bu), b,
            (%esub : N.Le(U32.to_nat(_), d); hfk_d),
            (%ebu : N.Le(U32.to_nat(bu), _); N.le_refl(U32.to_nat(bu))))
          view.nat.le_from_T(U32.to_nat(fvc), Nat.add(d, b), (%hadd : N.Le(_, Nat.add(d, b)); hsum)),
        hngt =>
          view.nat.le_from_T(U32.to_nat(fvc), Nat.add(d, b),
            N.le_trans(U32.to_nat(fvc), b, Nat.add(d, b),
              (%ebu : N.Le(U32.to_nat(fvc), _); view.u32.not_gt_le(fvc, bu, hngt)),
              view.nat.le_to_T(b, Nat.add(d, b), view.nat.le_add_r_weak(b, d)))))
      +ekid = Hp.view.kid(f, x, m, c, e, k, t, r, hzb)
      +hrc = view.rc_fv.use_some(t, k, view.kid.some(k, t, hzv), f, x, m, ch, d, e, b, ekid, hlt_c, hfc_db, ih)
      K.bool.or_r(U32.is_zero(U32.and(Hp.V.mask(m, c), bit)), Hp.V.rc(f, m, ch, Nat.add(d, b)), hrc))

def Hp.view.rc_fv(g, x, m, c, d, e, t, hs, hf, r):
  match g:
    case 0n:
      view.maybe.absurd(Bk.Term, {Hp.V.rc(0n, m, c, d) == True{} : Bool}, t, r)
    case 1n+f:
      +hc = Hp.view.chk(1n+f, x, m, c, e, t, r)
      +hfv = view.chk.fv(x, m, c, e, t, hc)
      +emk = view.mask.no_build(m, c, view.chk.build_f(x, m, c, e, t, hc))
      K.bool.case(U32.is_zero(Hp.Tg(m, c)), {Hp.V.rc(1n+f, m, c, d) == True{} : Bool},
        ht =>
          %Equal.sym(Bool, U32.is_zero(Hp.Tg(m, c)), True{}, ht) :
            {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d),
              Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
              Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) &&
              Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 4), Hp.V.rc(f, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))))) == True{} : Bool}
          +hfv0 = {(%ht : {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || U32.is_eq(Hp.Fv(m, c), Hp.V.fv.var(Hp.Fd(2n, m, c))),
            U32.is_eq(Hp.Fv(m, c), Hp.V.fv.kids(m, c))) == True{} : Bool}; hfv) :
            {U32.is_zero(Hp.Fv(m, c)) || U32.is_eq(Hp.Fv(m, c), Hp.V.fv.var(Hp.Fd(2n, m, c))) == True{} : Bool}}
          K.bool.case(U32.is_zero(Hp.Fv(m, c)),
            {U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d) == True{} : Bool},
            hz => K.bool.or_l(U32.is_zero(Hp.Fv(m, c)), Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d), hz),
            hnz =>
              +heq = agree.u32.cmp.eq(Hp.Fv(m, c), Hp.V.fv.var(Hp.Fd(2n, m, c)),
                (%hnz : {Bool.or(_, U32.is_eq(Hp.Fv(m, c), Hp.V.fv.var(Hp.Fd(2n, m, c)))) == True{} : Bool}; hfv0))
              K.bool.case(U32.is_lt(Hp.Fd(2n, m, c), 524286),
                {U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d) == True{} : Bool},
                hlt =>
                  +efv = Equal.trans(U32, Hp.Fv(m, c), Hp.V.fv.var(Hp.Fd(2n, m, c)), U32.inc(Hp.Fd(2n, m, c)), heq,
                    (%Equal.sym(Bool, U32.is_lt(Hp.Fd(2n, m, c), 524286), True{}, hlt) :
                      {Bool.pick(U32, _, U32.inc(Hp.Fd(2n, m, c)), 524287) == U32.inc(Hp.Fd(2n, m, c)) : U32}; {==}))
                  +enat = Equal.trans(Nat, U32.to_nat(Hp.Fv(m, c)), U32.to_nat(U32.inc(Hp.Fd(2n, m, c))), 1n+U32.to_nat(Hp.Fd(2n, m, c)),
                    Equal.cong(U32, Nat, z => U32.to_nat(z), Hp.Fv(m, c), U32.inc(Hp.Fd(2n, m, c)), efv),
                    view.u32.inc_exact(Hp.Fd(2n, m, c), 524286, hlt))
                  K.bool.or_r(U32.is_zero(Hp.Fv(m, c)), Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d),
                    view.nat.le_succ_lt(U32.to_nat(Hp.Fd(2n, m, c)), d, (%enat : {Nat.is_le(_, d) == True{} : Bool}; hf))),
                hnlt =>
                  +efv = Equal.trans(U32, Hp.Fv(m, c), Hp.V.fv.var(Hp.Fd(2n, m, c)), 524287, heq,
                    (%Equal.sym(Bool, U32.is_lt(Hp.Fd(2n, m, c), 524286), False{}, hnlt) :
                      {Bool.pick(U32, _, U32.inc(Hp.Fd(2n, m, c)), 524287) == 524287 : U32}; {==}))
                  K.bool.ff({U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d) == True{} : Bool},
                    (%efv : {U32.is_lt(_, 524287) == True{} : Bool}; hs)))),
        hnt =>
          %Equal.sym(Bool, U32.is_zero(Hp.Tg(m, c)), False{}, hnt) :
            {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d),
              Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
              Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) &&
              Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 4), Hp.V.rc(f, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))))) == True{} : Bool}
          +heq = agree.u32.cmp.eq(Hp.Fv(m, c), Hp.V.fv.kids(m, c),
            (%hnt : {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || U32.is_eq(Hp.Fv(m, c), Hp.V.fv.var(Hp.Fd(2n, m, c))),
              U32.is_eq(Hp.Fv(m, c), Hp.V.fv.kids(m, c))) == True{} : Bool}; hfv))
          +k2 = Hp.V.fv.kid(m, c, 2n, 1)
          +k3 = Hp.V.fv.kid(m, c, 3n, 2)
          +k4 = Hp.V.fv.kid(m, c, 4n, 4)
          +h2le = {(%Equal.sym(U32, Hp.Fv(m, c), Hp.V.fv.kids(m, c), heq) : {U32.is_le(k2, _) == True{} : Bool};
            view.u32.max_le_l(k2, U32.max(k3, k4))) : {U32.is_le(k2, Hp.Fv(m, c)) == True{} : Bool}}
          +h34le = {(%Equal.sym(U32, Hp.Fv(m, c), Hp.V.fv.kids(m, c), heq) : {U32.is_le(U32.max(k3, k4), _) == True{} : Bool};
            view.u32.max_le_r(k2, U32.max(k3, k4))) : {U32.is_le(U32.max(k3, k4), Hp.Fv(m, c)) == True{} : Bool}}
          +h3le = view.u32.of_nat_le(k3, Hp.Fv(m, c),
            N.le_trans(U32.to_nat(k3), U32.to_nat(U32.max(k3, k4)), U32.to_nat(Hp.Fv(m, c)),
              view.u32.le_to_nat(k3, U32.max(k3, k4), view.u32.max_le_l(k3, k4)),
              view.u32.le_to_nat(U32.max(k3, k4), Hp.Fv(m, c), h34le)))
          +h4le = view.u32.of_nat_le(k4, Hp.Fv(m, c),
            N.le_trans(U32.to_nat(k4), U32.to_nat(U32.max(k3, k4)), U32.to_nat(Hp.Fv(m, c)),
              view.u32.le_to_nat(k4, U32.max(k3, k4), view.u32.max_le_r(k3, k4)),
              view.u32.le_to_nat(U32.max(k3, k4), Hp.Fv(m, c), h34le)))
          view.bool.and3_i(
            Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))),
            Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))),
            Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 4), Hp.V.rc(f, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n)))),
            view.rc_fv.kid(f, x, m, c, d, e, 2n, 1, t, {==}, emk, hs, hf, h2le, r,
              u => hsb => hfb => rb => Hp.view.rc_fv(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)),
                Nat.add(e, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), u, hsb, hfb, rb)),
            view.rc_fv.kid(f, x, m, c, d, e, 3n, 2, t, {==}, emk, hs, hf, h3le, r,
              u => hsb => hfb => rb => Hp.view.rc_fv(f, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)),
                Nat.add(e, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), u, hsb, hfb, rb)),
            view.rc_fv.kid(f, x, m, c, d, e, 4n, 4, t, {==}, emk, hs, hf, h4le, r,
              u => hsb => hfb => rb => Hp.view.rc_fv(f, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n)),
                Nat.add(e, Hs.Tbl.bind(Hp.Tg(m, c), 4n)), u, hsb, hfb, rb))))
