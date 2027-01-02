import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Shared/proofs/kit.bend as K
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/free_typed.bend as FT
import ../../../Theory/proofs/typed_data.bend as TD
import ../store.bend as S
import ../check.bend as Ch
import ./meaning.bend as Mg
import ./store_bits.bend as SB
import ./check_base.bend as B
import ./check_cod.bend as Cd
import ../../../Shared/proofs/split.bend as By

# Quantities as numbers
# =====================
#
# A quantity of a row has two bits; each fact is one of four cases.

def V2(b0: Bool, b1: Bool) -> U32:
  SB.W(b0, b1, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{})

type Two<-q: U32> is Data:
  Two{b0: Bool, b1: Bool, e: {q == V2(b0, b1) : U32}}

def two(+q: U32, h: B.IsQuan(q)) -> Two<q>:
  {\{SB.Shape2: b0 => b1 => e => Two{b0, b1, e}; \{}} : @s2: SB.Shape2<q> -> Two<q>}(Cd.quan_shape(q, h))

def live(+q: U32, hq: B.IsQuan(q), h: {Ch.Quan.is_live(q) == True{} : Bool}) -> {Ev.Quan.live(Mg.Quan.of(q)) == True{} : Bool}:
  {\{Two: +b0 => +b1 => +e => (%Equal.sym(U32, q, V2(b0, b1), e) : {Ev.Quan.live(Mg.Quan.of(_)) == True{} : Bool}; {\{True: \{True: h2 => K.ff({Ev.Quan.live(Mg.Quan.of(V2(True{}, True{}))) == True{} : Bool}, h2); \{False: h2 => {==}; \{}}}; \{False: \{True: h2 => {==}; \{False: h2 => K.ff({Ev.Quan.live(Mg.Quan.of(V2(False{}, False{}))) == True{} : Bool}, h2); \{}}}; \{}}} : @b02: Bool -> @b12: Bool -> @h2: {Ch.Quan.is_live(V2(b02, b12)) == True{} : Bool} -> {Ev.Quan.live(Mg.Quan.of(V2(b02, b12))) == True{} : Bool}}(b0, b1, (%e : {Ch.Quan.is_live(_) == True{} : Bool}; h))); \{}} : @s2: Two<q> -> {Ev.Quan.live(Mg.Quan.of(q)) == True{} : Bool}}(two(q, hq))

def not_four(+q: U32, hq: B.IsQuan(q)) -> {False{} == U32.is_eq(q, 4) : Bool}:
  {\{Two: +b0 => +b1 => +e => (%Equal.sym(U32, q, V2(b0, b1), e) : {False{} == U32.is_eq(_, 4) : Bool}; By.bool(b0, b02 => {False{} == U32.is_eq(V2(b02, b1), 4) : Bool}, By.bool(b1, b12 => {False{} == U32.is_eq(V2(True{}, b12), 4) : Bool}, {==}, {==}), By.bool(b1, b12 => {False{} == U32.is_eq(V2(False{}, b12), 4) : Bool}, {==}, {==}))); \{}} : @s2: Two<q> -> {False{} == U32.is_eq(q, 4) : Bool}}(two(q, hq))

def four_not(+q: U32, hq: B.IsQuan(q)) -> {False{} == U32.is_eq(4, q) : Bool}:
  {\{Two: +b0 => +b1 => +e => (%Equal.sym(U32, q, V2(b0, b1), e) : {False{} == U32.is_eq(4, _) : Bool}; By.bool(b0, b02 => {False{} == U32.is_eq(4, V2(b02, b1)) : Bool}, By.bool(b1, b12 => {False{} == U32.is_eq(4, V2(True{}, b12)) : Bool}, {==}, {==}), By.bool(b1, b12 => {False{} == U32.is_eq(4, V2(False{}, b12)) : Bool}, {==}, {==}))); \{}} : @s2: Two<q> -> {False{} == U32.is_eq(4, q) : Bool}}(two(q, hq))

def lives(+p: U32, +q: U32, hp: B.IsQuan(p), hq: B.IsQuan(q), h: {Bool.and(U32.is_lt(p, 3), U32.is_eq(U32.min(p, 1), U32.min(q, 1))) == True{} : Bool}) -> {Ev.Quan.lives_as(Mg.Quan.of(p), Mg.Quan.of(q)) == True{} : Bool}:
  {\{Two: +a0 => +a1 => +e => \{Two: +b0 => +b1 => +f => (%Equal.sym(U32, p, V2(a0, a1), e) : {Ev.Quan.lives_as(Mg.Quan.of(_), Mg.Quan.of(q)) == True{} : Bool}; %Equal.sym(U32, q, V2(b0, b1), f) : {Ev.Quan.lives_as(Mg.Quan.of(V2(a0, a1)), Mg.Quan.of(_)) == True{} : Bool}; {\{True: \{True: \{True: \{True: h2 => K.ff({Ev.Quan.lives_as(Mg.Quan.of(V2(True{}, True{})), Mg.Quan.of(V2(True{}, True{}))) == True{} : Bool}, h2); \{False: h2 => K.ff({Ev.Quan.lives_as(Mg.Quan.of(V2(True{}, True{})), Mg.Quan.of(V2(True{}, False{}))) == True{} : Bool}, h2); \{}}}; \{False: \{True: h2 => K.ff({Ev.Quan.lives_as(Mg.Quan.of(V2(True{}, True{})), Mg.Quan.of(V2(False{}, True{}))) == True{} : Bool}, h2); \{False: h2 => K.ff({Ev.Quan.lives_as(Mg.Quan.of(V2(True{}, True{})), Mg.Quan.of(V2(False{}, False{}))) == True{} : Bool}, h2); \{}}}; \{}}}; \{False: \{True: \{True: h2 => {==}; \{False: h2 => {==}; \{}}}; \{False: \{True: h2 => {==}; \{False: h2 => K.ff({Ev.Quan.lives_as(Mg.Quan.of(V2(True{}, False{})), Mg.Quan.of(V2(False{}, False{}))) == True{} : Bool}, h2); \{}}}; \{}}}; \{}}}; \{False: \{True: \{True: \{True: h2 => {==}; \{False: h2 => {==}; \{}}}; \{False: \{True: h2 => {==}; \{False: h2 => K.ff({Ev.Quan.lives_as(Mg.Quan.of(V2(False{}, True{})), Mg.Quan.of(V2(False{}, False{}))) == True{} : Bool}, h2); \{}}}; \{}}}; \{False: \{True: \{True: h2 => K.ff({Ev.Quan.lives_as(Mg.Quan.of(V2(False{}, False{})), Mg.Quan.of(V2(True{}, True{}))) == True{} : Bool}, h2); \{False: h2 => K.ff({Ev.Quan.lives_as(Mg.Quan.of(V2(False{}, False{})), Mg.Quan.of(V2(True{}, False{}))) == True{} : Bool}, h2); \{}}}; \{False: \{True: h2 => K.ff({Ev.Quan.lives_as(Mg.Quan.of(V2(False{}, False{})), Mg.Quan.of(V2(False{}, True{}))) == True{} : Bool}, h2); \{False: h2 => {==}; \{}}}; \{}}}; \{}}}; \{}}} : @a02: Bool -> @a12: Bool -> @b02: Bool -> @b12: Bool -> @h2: {Bool.and(U32.is_lt(V2(a02, a12), 3), U32.is_eq(U32.min(V2(a02, a12), 1), U32.min(V2(b02, b12), 1))) == True{} : Bool} -> {Ev.Quan.lives_as(Mg.Quan.of(V2(a02, a12)), Mg.Quan.of(V2(b02, b12))) == True{} : Bool}}(a0, a1, b0, b1, (%e : {Bool.and(U32.is_lt(_, 3), U32.is_eq(U32.min(_, 1), U32.min(V2(b0, b1), 1))) == True{} : Bool}; (%f : {Bool.and(U32.is_lt(p, 3), U32.is_eq(U32.min(p, 1), U32.min(_, 1))) == True{} : Bool}; h)))); \{}}; \{}} : @s2: Two<p> -> @t2: Two<q> -> {Ev.Quan.lives_as(Mg.Quan.of(p), Mg.Quan.of(q)) == True{} : Bool}}(two(p, hp), two(q, hq))

def fld_is(+p: U32, +q: U32, hp: B.IsQuan(p), hq: B.IsQuan(q)) -> B.IsQuan(S.Quan.fld(p, q)):
  {\{Two: +a0 => +a1 => +e => \{Two: +b0 => +b1 => +f => (%Equal.sym(U32, p, V2(a0, a1), e) : B.IsQuan(S.Quan.fld(_, q)); %Equal.sym(U32, q, V2(b0, b1), f) : B.IsQuan(S.Quan.fld(V2(a0, a1), _)); {\{True: \{True: \{True: \{True: {==}; \{False: {==}; \{}}}; \{False: \{True: {==}; \{False: {==}; \{}}}; \{}}}; \{False: \{True: \{True: {==}; \{False: {==}; \{}}}; \{False: \{True: {==}; \{False: {==}; \{}}}; \{}}}; \{}}}; \{False: \{True: \{True: \{True: {==}; \{False: {==}; \{}}}; \{False: \{True: {==}; \{False: {==}; \{}}}; \{}}}; \{False: \{True: \{True: {==}; \{False: {==}; \{}}}; \{False: \{True: {==}; \{False: {==}; \{}}}; \{}}}; \{}}}; \{}}} : @a02: Bool -> @a12: Bool -> @b02: Bool -> @b12: Bool -> B.IsQuan(S.Quan.fld(V2(a02, a12), V2(b02, b12)))}(a0, a1, b0, b1)); \{}}; \{}} : @s2: Two<p> -> @t2: Two<q> -> B.IsQuan(S.Quan.fld(p, q))}(two(p, hp), two(q, hq))

def fld_same(+p: U32, +q: U32, hp: B.IsQuan(p), hq: B.IsQuan(q)) -> {Mg.Quan.of(S.Quan.fld(p, q)) == Ev.Quan.fld(Mg.Quan.of(p), Mg.Quan.of(q)) : Bk.Quan}:
  {\{Two: +a0 => +a1 => +e => \{Two: +b0 => +b1 => +f => (%Equal.sym(U32, p, V2(a0, a1), e) : {Mg.Quan.of(S.Quan.fld(_, q)) == Ev.Quan.fld(Mg.Quan.of(_), Mg.Quan.of(q)) : Bk.Quan}; %Equal.sym(U32, q, V2(b0, b1), f) : {Mg.Quan.of(S.Quan.fld(V2(a0, a1), _)) == Ev.Quan.fld(Mg.Quan.of(V2(a0, a1)), Mg.Quan.of(_)) : Bk.Quan}; {\{True: \{True: \{True: \{True: {==}; \{False: {==}; \{}}}; \{False: \{True: {==}; \{False: {==}; \{}}}; \{}}}; \{False: \{True: \{True: {==}; \{False: {==}; \{}}}; \{False: \{True: {==}; \{False: {==}; \{}}}; \{}}}; \{}}}; \{False: \{True: \{True: \{True: {==}; \{False: {==}; \{}}}; \{False: \{True: {==}; \{False: {==}; \{}}}; \{}}}; \{False: \{True: \{True: {==}; \{False: {==}; \{}}}; \{False: \{True: {==}; \{False: {==}; \{}}}; \{}}}; \{}}}; \{}}} : @a02: Bool -> @a12: Bool -> @b02: Bool -> @b12: Bool -> {Mg.Quan.of(S.Quan.fld(V2(a02, a12), V2(b02, b12))) == Ev.Quan.fld(Mg.Quan.of(V2(a02, a12)), Mg.Quan.of(V2(b02, b12))) : Bk.Quan}}(a0, a1, b0, b1)); \{}}; \{}} : @s2: Two<p> -> @t2: Two<q> -> {Mg.Quan.of(S.Quan.fld(p, q)) == Ev.Quan.fld(Mg.Quan.of(p), Mg.Quan.of(q)) : Bk.Quan}}(two(p, hp), two(q, hq))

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

def asks_no(+q: U32, hq: B.IsQuan(q), +n: Bool, h: {Bool.and(U32.is_gt(q, 1), n) == False{} : Bool}) -> Free<Mg.Quan.of(q), n>:
  {\{Two: +b0 => +b1 => +e => (%Equal.sym(U32, q, V2(b0, b1), e) : Free<Mg.Quan.of(_), n>; {\{True: \{True: h2 => Free.other{h2}; \{False: h2 => Free.quan{{==}}; \{}}}; \{False: \{True: h2 => Free.other{h2}; \{False: h2 => Free.quan{{==}}; \{}}}; \{}}} : @b02: Bool -> @b12: Bool -> @h2: {Bool.and(U32.is_gt(V2(b02, b12), 1), n) == False{} : Bool} -> Free<Mg.Quan.of(V2(b02, b12)), n>}(b0, b1, (%e : {Bool.and(U32.is_gt(_, 1), n) == False{} : Bool}; h))); \{}} : @s2: Two<q> -> Free<Mg.Quan.of(q), n>}(two(q, hq))

def data_unit(q: Bk.Quan, e: {Is.q2(q) == False{} : Bool}, -ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -A: Bk.Term) -> TD.TypedD.data(ds, G, q, A):
  match q:
    case Bk.Quan.Q0{}:
      Unit{}
    case Bk.Quan.Q1{}:
      Unit{}
    case Bk.Quan.Q2{}:
      K.ft(TD.TypedD.data(ds, G, q, A), e)

def data_any(q: Bk.Quan, -ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -A: Bk.Term, p: TD.TypedD<ds, G, A, Th.Term.T2()>) -> TD.TypedD.data(ds, G, q, A):
  match q:
    case Bk.Quan.Q0{}:
      Unit{}
    case Bk.Quan.Q1{}:
      Unit{}
    case Bk.Quan.Q2{}:
      p
