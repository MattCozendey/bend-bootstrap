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
  SB.w.of3(b0, b1)

type Two<-q: U32> is Data:
  Two{b0: Bool, b1: Bool, e: {q == V2(b0, b1) : U32}}

def two(+q: U32, h: B.IsQuan(q)) -> Two<q>:
  {\{SB.Shape2: b0 => b1 => e => Two{b0, b1, e}; \{}} : @s2: SB.Shape2<q> -> Two<q>}(Cd.quan_shape(q, h))

def live(+q: U32, hq: B.IsQuan(q), h: K.Yes(Ch.Quan.is_live(q))) -> K.Yes(Ev.Quan.live(Mg.Quan.of(q))):
  {\{Two: +b0 => +b1 => +e => (%Equal.sym(U32, q, V2(b0, b1), e) : K.Yes(Ev.Quan.live(Mg.Quan.of(_))); {\{True: \{True: h2 => K.ff(K.Yes(Ev.Quan.live(Mg.Quan.of(V2(True{}, True{})))), h2); \{False: h2 => {==}; \{}}}; \{False: \{True: h2 => {==}; \{False: h2 => K.ff(K.Yes(Ev.Quan.live(Mg.Quan.of(V2(False{}, False{})))), h2); \{}}}; \{}}} : @b02: Bool -> @b12: Bool -> @h2: K.Yes(Ch.Quan.is_live(V2(b02, b12))) -> K.Yes(Ev.Quan.live(Mg.Quan.of(V2(b02, b12))))}(b0, b1, (%e : K.Yes(Ch.Quan.is_live(_)); h))); \{}} : @s2: Two<q> -> K.Yes(Ev.Quan.live(Mg.Quan.of(q)))}(two(q, hq))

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
  Free.quan{e: K.No(Is.q2(q))}
  Free.other{e: K.No(n)}

def data_unit(q: Bk.Quan, e: K.No(Is.q2(q)), -ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -A: Bk.Term) -> TD.TypedD.data(ds, G, q, A):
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
