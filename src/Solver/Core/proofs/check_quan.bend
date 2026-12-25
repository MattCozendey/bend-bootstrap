import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/free_typed.bend as FT
import ../../../Theory/proofs/typed_data.bend as TD
import ../store.bend as S
import ../check.bend as Ch
import ./meaning.bend as Mg
import ./store_bits.bend as SB
import ./check_base.bend as B
import ./check_cod.bend as Cd

# Quantities as numbers
# =====================
#
# A quantity of a row has two bits; each fact is one of four cases.

def V2(b0: Bool, b1: Bool) -> U32:
  SB.W(b0, b1, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{})

type Two<-q: U32> is Data:
  Two{b0: Bool, b1: Bool, e: {q == V2(b0, b1) : U32}}

def two.of(-q: U32, s: SB.Shape2<q>) -> Two<q>:
  match s:
    case SB.Shape2{b0, b1, e}:
      Two{b0, b1, e}

def two(+q: U32, h: B.IsQuan(q)) -> Two<q>:
  two.of(q, Cd.quan_shape(q, h))

def live.at(b0: Bool, b1: Bool, h: {Ch.Quan.is_live(V2(b0, b1)) == True{} : Bool}) -> {Ev.Quan.live(Mg.Quan.of(V2(b0, b1))) == True{} : Bool}:
  match b0 b1:
    case True{} True{}:
      K.ff({Ev.Quan.live(Mg.Quan.of(V2(True{}, True{}))) == True{} : Bool}, h)
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      K.ff({Ev.Quan.live(Mg.Quan.of(V2(False{}, False{}))) == True{} : Bool}, h)

def live.go(+q: U32, s: Two<q>, h: {Ch.Quan.is_live(q) == True{} : Bool}) -> {Ev.Quan.live(Mg.Quan.of(q)) == True{} : Bool}:
  match s:
    case Two{+b0, +b1, +e}:
      %Equal.sym(U32, q, V2(b0, b1), e) : {Ev.Quan.live(Mg.Quan.of(_)) == True{} : Bool}
      live.at(b0, b1, (%e : {Ch.Quan.is_live(_) == True{} : Bool}; h))

def live(+q: U32, hq: B.IsQuan(q), h: {Ch.Quan.is_live(q) == True{} : Bool}) -> {Ev.Quan.live(Mg.Quan.of(q)) == True{} : Bool}:
  live.go(q, two(q, hq), h)

# 4 stands for no quantity
def not_four.at(b0: Bool, b1: Bool) -> {False{} == U32.is_eq(V2(b0, b1), 4) : Bool}:
  match b0 b1:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def not_four.go(+q: U32, s: Two<q>) -> {False{} == U32.is_eq(q, 4) : Bool}:
  match s:
    case Two{+b0, +b1, +e}:
      %Equal.sym(U32, q, V2(b0, b1), e) : {False{} == U32.is_eq(_, 4) : Bool}
      not_four.at(b0, b1)

def not_four(+q: U32, hq: B.IsQuan(q)) -> {False{} == U32.is_eq(q, 4) : Bool}:
  not_four.go(q, two(q, hq))

def four_not.at(b0: Bool, b1: Bool) -> {False{} == U32.is_eq(4, V2(b0, b1)) : Bool}:
  match b0 b1:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def four_not.go(+q: U32, s: Two<q>) -> {False{} == U32.is_eq(4, q) : Bool}:
  match s:
    case Two{+b0, +b1, +e}:
      %Equal.sym(U32, q, V2(b0, b1), e) : {False{} == U32.is_eq(4, _) : Bool}
      four_not.at(b0, b1)

def four_not(+q: U32, hq: B.IsQuan(q)) -> {False{} == U32.is_eq(4, q) : Bool}:
  four_not.go(q, two(q, hq))

# λ at q for a ∀ at p
def lives.at(a0: Bool, a1: Bool, b0: Bool, b1: Bool, h: {Bool.and(U32.is_lt(V2(a0, a1), 3), U32.is_eq(U32.min(V2(a0, a1), 1), U32.min(V2(b0, b1), 1))) == True{} : Bool}) -> {Ev.Quan.lives_as(Mg.Quan.of(V2(a0, a1)), Mg.Quan.of(V2(b0, b1))) == True{} : Bool}:
  match a0 a1 b0 b1:
    case True{} True{} True{} True{}:
      K.ff({Ev.Quan.lives_as(Mg.Quan.of(V2(True{}, True{})), Mg.Quan.of(V2(True{}, True{}))) == True{} : Bool}, h)
    case True{} True{} True{} False{}:
      K.ff({Ev.Quan.lives_as(Mg.Quan.of(V2(True{}, True{})), Mg.Quan.of(V2(True{}, False{}))) == True{} : Bool}, h)
    case True{} True{} False{} True{}:
      K.ff({Ev.Quan.lives_as(Mg.Quan.of(V2(True{}, True{})), Mg.Quan.of(V2(False{}, True{}))) == True{} : Bool}, h)
    case True{} True{} False{} False{}:
      K.ff({Ev.Quan.lives_as(Mg.Quan.of(V2(True{}, True{})), Mg.Quan.of(V2(False{}, False{}))) == True{} : Bool}, h)
    case True{} False{} True{} True{}:
      {==}
    case True{} False{} True{} False{}:
      {==}
    case True{} False{} False{} True{}:
      {==}
    case True{} False{} False{} False{}:
      K.ff({Ev.Quan.lives_as(Mg.Quan.of(V2(True{}, False{})), Mg.Quan.of(V2(False{}, False{}))) == True{} : Bool}, h)
    case False{} True{} True{} True{}:
      {==}
    case False{} True{} True{} False{}:
      {==}
    case False{} True{} False{} True{}:
      {==}
    case False{} True{} False{} False{}:
      K.ff({Ev.Quan.lives_as(Mg.Quan.of(V2(False{}, True{})), Mg.Quan.of(V2(False{}, False{}))) == True{} : Bool}, h)
    case False{} False{} True{} True{}:
      K.ff({Ev.Quan.lives_as(Mg.Quan.of(V2(False{}, False{})), Mg.Quan.of(V2(True{}, True{}))) == True{} : Bool}, h)
    case False{} False{} True{} False{}:
      K.ff({Ev.Quan.lives_as(Mg.Quan.of(V2(False{}, False{})), Mg.Quan.of(V2(True{}, False{}))) == True{} : Bool}, h)
    case False{} False{} False{} True{}:
      K.ff({Ev.Quan.lives_as(Mg.Quan.of(V2(False{}, False{})), Mg.Quan.of(V2(False{}, True{}))) == True{} : Bool}, h)
    case False{} False{} False{} False{}:
      {==}

def lives.go(+p: U32, +q: U32, s: Two<p>, t: Two<q>, h: {Bool.and(U32.is_lt(p, 3), U32.is_eq(U32.min(p, 1), U32.min(q, 1))) == True{} : Bool}) -> {Ev.Quan.lives_as(Mg.Quan.of(p), Mg.Quan.of(q)) == True{} : Bool}:
  match s t:
    case Two{+a0, +a1, +e} Two{+b0, +b1, +f}:
      %Equal.sym(U32, p, V2(a0, a1), e) : {Ev.Quan.lives_as(Mg.Quan.of(_), Mg.Quan.of(q)) == True{} : Bool}
      %Equal.sym(U32, q, V2(b0, b1), f) : {Ev.Quan.lives_as(Mg.Quan.of(V2(a0, a1)), Mg.Quan.of(_)) == True{} : Bool}
      lives.at(a0, a1, b0, b1, (%e : {Bool.and(U32.is_lt(_, 3), U32.is_eq(U32.min(_, 1), U32.min(V2(b0, b1), 1))) == True{} : Bool}; (%f : {Bool.and(U32.is_lt(p, 3), U32.is_eq(U32.min(p, 1), U32.min(_, 1))) == True{} : Bool}; h)))

def lives(+p: U32, +q: U32, hp: B.IsQuan(p), hq: B.IsQuan(q), h: {Bool.and(U32.is_lt(p, 3), U32.is_eq(U32.min(p, 1), U32.min(q, 1))) == True{} : Bool}) -> {Ev.Quan.lives_as(Mg.Quan.of(p), Mg.Quan.of(q)) == True{} : Bool}:
  lives.go(p, q, two(p, hp), two(q, hq), h)

# the first field of a pair at p, used at q
def fld_is.at(a0: Bool, a1: Bool, b0: Bool, b1: Bool) -> B.IsQuan(S.Quan.fld(V2(a0, a1), V2(b0, b1))):
  match a0 a1 b0 b1:
    case True{} True{} True{} True{}:
      {==}
    case True{} True{} True{} False{}:
      {==}
    case True{} True{} False{} True{}:
      {==}
    case True{} True{} False{} False{}:
      {==}
    case True{} False{} True{} True{}:
      {==}
    case True{} False{} True{} False{}:
      {==}
    case True{} False{} False{} True{}:
      {==}
    case True{} False{} False{} False{}:
      {==}
    case False{} True{} True{} True{}:
      {==}
    case False{} True{} True{} False{}:
      {==}
    case False{} True{} False{} True{}:
      {==}
    case False{} True{} False{} False{}:
      {==}
    case False{} False{} True{} True{}:
      {==}
    case False{} False{} True{} False{}:
      {==}
    case False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} False{}:
      {==}

def fld_is.go(+p: U32, +q: U32, s: Two<p>, t: Two<q>) -> B.IsQuan(S.Quan.fld(p, q)):
  match s t:
    case Two{+a0, +a1, +e} Two{+b0, +b1, +f}:
      %Equal.sym(U32, p, V2(a0, a1), e) : B.IsQuan(S.Quan.fld(_, q))
      %Equal.sym(U32, q, V2(b0, b1), f) : B.IsQuan(S.Quan.fld(V2(a0, a1), _))
      fld_is.at(a0, a1, b0, b1)

def fld_is(+p: U32, +q: U32, hp: B.IsQuan(p), hq: B.IsQuan(q)) -> B.IsQuan(S.Quan.fld(p, q)):
  fld_is.go(p, q, two(p, hp), two(q, hq))

def fld_same.at(a0: Bool, a1: Bool, b0: Bool, b1: Bool) -> {Mg.Quan.of(S.Quan.fld(V2(a0, a1), V2(b0, b1))) == Ev.Quan.fld(Mg.Quan.of(V2(a0, a1)), Mg.Quan.of(V2(b0, b1))) : Bk.Quan}:
  match a0 a1 b0 b1:
    case True{} True{} True{} True{}:
      {==}
    case True{} True{} True{} False{}:
      {==}
    case True{} True{} False{} True{}:
      {==}
    case True{} True{} False{} False{}:
      {==}
    case True{} False{} True{} True{}:
      {==}
    case True{} False{} True{} False{}:
      {==}
    case True{} False{} False{} True{}:
      {==}
    case True{} False{} False{} False{}:
      {==}
    case False{} True{} True{} True{}:
      {==}
    case False{} True{} True{} False{}:
      {==}
    case False{} True{} False{} True{}:
      {==}
    case False{} True{} False{} False{}:
      {==}
    case False{} False{} True{} True{}:
      {==}
    case False{} False{} True{} False{}:
      {==}
    case False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} False{}:
      {==}

def fld_same.go(+p: U32, +q: U32, s: Two<p>, t: Two<q>) -> {Mg.Quan.of(S.Quan.fld(p, q)) == Ev.Quan.fld(Mg.Quan.of(p), Mg.Quan.of(q)) : Bk.Quan}:
  match s t:
    case Two{+a0, +a1, +e} Two{+b0, +b1, +f}:
      %Equal.sym(U32, p, V2(a0, a1), e) : {Mg.Quan.of(S.Quan.fld(_, q)) == Ev.Quan.fld(Mg.Quan.of(_), Mg.Quan.of(q)) : Bk.Quan}
      %Equal.sym(U32, q, V2(b0, b1), f) : {Mg.Quan.of(S.Quan.fld(V2(a0, a1), _)) == Ev.Quan.fld(Mg.Quan.of(V2(a0, a1)), Mg.Quan.of(_)) : Bk.Quan}
      fld_same.at(a0, a1, b0, b1)

def fld_same(+p: U32, +q: U32, hp: B.IsQuan(p), hq: B.IsQuan(q)) -> {Mg.Quan.of(S.Quan.fld(p, q)) == Ev.Quan.fld(Mg.Quan.of(p), Mg.Quan.of(q)) : Bk.Quan}:
  fld_same.go(p, q, two(p, hp), two(q, hq))

# Data
# ----

def Is.q2(q: Bk.Quan) -> Bool:
  match q:
    case Bk.Quan.Q2{}:
      True{}
    case _:
      False{}

# no domain needs to be Data at q, or n is False
type Free<-q: Bk.Quan, -n: Bool> is Data:
  Free.quan{e: {Is.q2(q) == False{} : Bool}}
  Free.other{e: {n == False{} : Bool}}

def asks_no.at(b0: Bool, b1: Bool, n: Bool, h: {Bool.and(U32.is_gt(V2(b0, b1), 1), n) == False{} : Bool}) -> Free<Mg.Quan.of(V2(b0, b1)), n>:
  match b0 b1:
    case True{} True{}:
      Free.other{h}
    case True{} False{}:
      Free.quan{{==}}
    case False{} True{}:
      Free.other{h}
    case False{} False{}:
      Free.quan{{==}}

def asks_no.go(+q: U32, s: Two<q>, +n: Bool, h: {Bool.and(U32.is_gt(q, 1), n) == False{} : Bool}) -> Free<Mg.Quan.of(q), n>:
  match s:
    case Two{+b0, +b1, +e}:
      %Equal.sym(U32, q, V2(b0, b1), e) : Free<Mg.Quan.of(_), n>
      asks_no.at(b0, b1, n, (%e : {Bool.and(U32.is_gt(_, 1), n) == False{} : Bool}; h))

def asks_no(+q: U32, hq: B.IsQuan(q), +n: Bool, h: {Bool.and(U32.is_gt(q, 1), n) == False{} : Bool}) -> Free<Mg.Quan.of(q), n>:
  asks_no.go(q, two(q, hq), n, h)

def data_unit(q: Bk.Quan, e: {Is.q2(q) == False{} : Bool}, -ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -A: Bk.Term) -> TD.TypedD.data(ds, G, q, A):
  match q:
    case Bk.Quan.Q0{}:
      Unit{}
    case Bk.Quan.Q1{}:
      Unit{}
    case Bk.Quan.Q2{}:
      K.ft(TD.TypedD.data(ds, G, Bk.Quan.Q2{}, A), e)

def data_any(q: Bk.Quan, -ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -A: Bk.Term, p: TD.TypedD<ds, G, A, Th.Term.T2()>) -> TD.TypedD.data(ds, G, q, A):
  match q:
    case Bk.Quan.Q0{}:
      Unit{}
    case Bk.Quan.Q1{}:
      Unit{}
    case Bk.Quan.Q2{}:
      p
